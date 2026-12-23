import Arche.Lessons.Sheaves.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fin.Parity

/-! Shared definitions for the folder: the Čech complex of a finite family of open sets with
alternating cochains, as in the atom `top.sheaves.cech`, with `δδ = 0`, the groups `H F U n`, and
their descriptions in the degrees `0` and `1`. -/

namespace Arche.Lessons.Sheaves
open TopologicalSpace Equiv

/-! ### Alternating functions on lists -/

section Lists
variable {ι A : Type*} [AddCommGroup A] {n : ℕ}

/-- `f` changes its sign when two entries are exchanged, and is `0` when two entries are equal. -/
def Alt (f : (Fin n → ι) → A) : Prop :=
  (∀ i a b, a ≠ b → f (i ∘ swap a b) = -f i) ∧ ∀ i a b, a ≠ b → i a = i b → f i = 0

/-- The alternating sum over the lists with one entry left out. -/
def altSum (f : (Fin n → ι) → A) (i : Fin (n + 1) → ι) : A :=
  ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) • f (k.removeNth i)

lemma Alt.perm {f : (Fin n → ι) → A} (hf : Alt f) (s : Perm (Fin n)) (i : Fin n → ι) :
    f (i ∘ s) = (Perm.sign s : ℤ) • f i := by
  induction s using Perm.swap_induction_on' with
  | one => simp
  | mul_swap s a b hab ih =>
    rw [Perm.coe_mul, ← Function.comp_assoc, hf.1 _ a b hab, ih]
    simp [Perm.sign_swap hab]

lemma Alt.insertNth {f : (Fin (n + 1) → ι) → A} (hf : Alt f) (p : Fin (n + 1)) (x : ι)
    (v : Fin n → ι) : f (p.insertNth x v) = (-1 : ℤ) ^ (p : ℕ) • f (Fin.cons x v) := by
  rw [← Fin.cons_comp_cycleRange, hf.perm]
  simp

/-- If two entries are equal, the two terms in which one of them is left out cancel. -/
lemma Alt.cancel {f : (Fin n → ι) → A} (hf : Alt f) {v : Fin (n + 1) → ι} {i j : Fin (n + 1)}
    (hv : v i = v j) (hij : i ≠ j) :
    (-1 : ℤ) ^ (i : ℕ) • f (i.removeNth v) + (-1 : ℤ) ^ (j : ℕ) • f (j.removeNth v) = 0 := by
  rcases Fin.exists_succAbove_eq hij with ⟨i, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, m + 1 = n := by simp [i.pos]
  have e1 : (j.succAbove i).removeNth v = (i.predAbove j).insertNth (v j)
      (i.removeNth (j.removeNth v)) := by
    rw [← (i.predAbove j).insertNth_self_removeNth ((j.succAbove i).removeNth v),
      ← Fin.removeNth_removeNth_eq_swap]
    simp [Fin.removeNth, Fin.succAbove_succAbove_predAbove]
  have e2 : j.removeNth v = i.insertNth (v j) (i.removeNth (j.removeNth v)) := by
    rw [← hv]
    exact (i.insertNth_self_removeNth (j.removeNth v)).symm
  have e3 : f (j.removeNth v) = (-1 : ℤ) ^ (i : ℕ) • f (Fin.cons (v j)
      (i.removeNth (j.removeNth v))) := (congrArg f e2).trans (hf.insertNth i _ _)
  rw [e1, hf.insertNth, e3, smul_smul, smul_smul, ← pow_add, ← pow_add, Fin.neg_one_pow_succAbove_add_predAbove,
    add_comm (j : ℕ), neg_smul, neg_add_cancel]

lemma swap_ne {k a b : Fin (n + 1)} (ha : k ≠ a) (hb : k ≠ b) (hab : a ≠ b) :
    ∃ a' b' : Fin n, a' ≠ b' ∧ k.succAbove a' = a ∧ k.succAbove b' = b := by
  obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha.symm
  obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb.symm
  exact ⟨a', b', fun h => hab (h ▸ rfl), rfl, rfl⟩

/-- The alternating sum of an alternating function is alternating. -/
lemma Alt.altSum {f : (Fin n → ι) → A} (hf : Alt f) : Alt (altSum f) := by
  classical
  constructor
  · intro i a b hab
    have key : ∀ i : Fin (n + 1) → ι, Sheaves.altSum f i
        = ((-1 : ℤ) ^ (a : ℕ) • f (a.removeNth i) + (-1 : ℤ) ^ (b : ℕ) • f (b.removeNth i))
          + ∑ k ∈ (Finset.univ.erase a).erase b, (-1 : ℤ) ^ (k : ℕ) • f (k.removeNth i) := by
      intro i
      rw [Sheaves.altSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_assoc,
        ← Finset.add_sum_erase (Finset.univ.erase a) _
          (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
    -- the terms with `a` or `b` left out, by the list in which both places have the same entry
    have two : ∀ i : Fin (n + 1) → ι, (-1 : ℤ) ^ (a : ℕ) • f (a.removeNth (i ∘ swap a b))
        = -((-1 : ℤ) ^ (b : ℕ) • f (b.removeNth i)) := by
      intro i
      have h := hf.cancel (v := Function.update i b (i a)) (i := a) (j := b) (by simp [hab]) hab
      have e1 : a.removeNth (Function.update i b (i a)) = a.removeNth (i ∘ swap a b) := by
        funext t
        have ht : a.succAbove t ≠ a := Fin.succAbove_ne _ _
        by_cases h' : a.succAbove t = b
        · simp [Fin.removeNth, h']
        · simp [Fin.removeNth, h', swap_apply_of_ne_of_ne ht h']
      have e2 : b.removeNth (Function.update i b (i a)) = b.removeNth i := by
        funext t
        simp [Fin.removeNth, Fin.succAbove_ne]
      rw [e1, e2] at h
      exact eq_neg_of_add_eq_zero_left h
    have two' : (-1 : ℤ) ^ (b : ℕ) • f (b.removeNth (i ∘ swap a b))
        = -((-1 : ℤ) ^ (a : ℕ) • f (a.removeNth i)) := by
      have := two (i ∘ swap a b)
      rw [Function.comp_assoc, ← Perm.coe_mul, swap_mul_self, Perm.coe_one,
        Function.comp_id] at this
      rw [this, neg_neg]
    rw [key, key i, two, two', neg_add, neg_add, ← Finset.sum_neg_distrib, add_comm (-_) (-_)]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    obtain ⟨a', b', h', rfl, rfl⟩ := swap_ne hk.2 hk.1 hab
    rw [← smul_neg, ← hf.1 _ a' b' h']
    congr 2
    funext t
    simp only [Fin.removeNth, Function.comp]
    rw [Fin.succAbove_right_injective.swap_apply]
  · intro i a b hab h
    rw [Sheaves.altSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) _
          (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩), ← add_assoc, hf.cancel h hab,
      zero_add]
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    obtain ⟨a', b', h', rfl, rfl⟩ := swap_ne hk.2 hk.1 hab
    rw [hf.2 _ a' b' h' h, smul_zero]

/-- The alternating sum of an alternating sum is `0`: each list with two entries left out occurs
twice, with opposite signs. -/
lemma altSum_altSum (f : (Fin n → ι) → A) (i : Fin (n + 2) → ι) :
    altSum (altSum f) i = 0 := by
  simp only [altSum, Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨k, l⟩ -
    dsimp only
    rw [Fin.neg_one_pow_succAbove_add_predAbove, Fin.removeNth_removeNth_eq_swap, neg_smul,
      add_neg_cancel]
  · rintro ⟨k, l⟩ - - h
    exact Fin.succAbove_ne k l (congrArg Prod.fst h)
  · simp
  · rintro ⟨k, l⟩ -
    ext1
    · exact Fin.succAbove_succAbove_predAbove k l
    · exact Fin.predAbove_predAbove_succAbove k l

end Lists

variable {X : Type} [TopologicalSpace X] {m : ℕ}

/-! ### The complex -/

/-- `U_{i_0 … i_n} = U_{i_0} ∩ ⋯ ∩ U_{i_n}`. -/
def inter (U : Fin m → Opens X) {n : ℕ} (i : Fin n → Fin m) : Opens X := ⨅ k, U (i k)

lemma mem_inter {U : Fin m → Opens X} {n : ℕ} {i : Fin n → Fin m} {x : X} :
    x ∈ inter U i ↔ ∀ k, x ∈ U (i k) := by
  rw [inter, ← SetLike.mem_coe, Opens.coe_iInf]; simp

lemma inter_le (U : Fin m → Opens X) {n : ℕ} (i : Fin n → Fin m) (k : Fin n) :
    inter U i ≤ U (i k) := iInf_le _ k

lemma inter_comp_le (U : Fin m → Opens X) {n : ℕ} (i : Fin n → Fin m) (s : Perm (Fin n)) :
    inter U (i ∘ s) ≤ inter U i :=
  fun x hx => mem_inter.2 fun k => by simpa using mem_inter.1 hx (s.symm k)

lemma inter_removeNth_le (U : Fin m → Opens X) {n : ℕ} (i : Fin (n + 1) → Fin m)
    (k : Fin (n + 1)) : inter U i ≤ inter U (k.removeNth i) :=
  fun _ hx => mem_inter.2 fun _ => mem_inter.1 hx _

variable (F : Presheaf X) (U : Fin m → Opens X)

/-- The group `C^n` of alternating cochains: families `f_{i_0 … i_n} ∈ F(U_{i_0 … i_n})` that change
their sign when two indices are exchanged and are `0` when two indices are equal. -/
def C (n : ℕ) : AddSubgroup (∀ i : Fin (n + 1) → Fin m, F.sec (inter U i)) where
  carrier := {f | (∀ i a b, a ≠ b → f (i ∘ swap a b) = -F.res (inter_comp_le U i _) (f i)) ∧
    ∀ i a b, a ≠ b → i a = i b → f i = 0}
  zero_mem' := ⟨fun _ _ _ _ => by simp, fun _ _ _ _ _ => rfl⟩
  add_mem' := fun {f g} hf hg =>
    ⟨fun i a b h => by simp [hf.1 i a b h, hg.1 i a b h, add_comm],
      fun i a b h e => by simp [hf.2 i a b h e, hg.2 i a b h e]⟩
  neg_mem' := fun {f} hf =>
    ⟨fun i a b h => by simp [hf.1 i a b h], fun i a b h e => by simp [hf.2 i a b h e]⟩

variable {F U}

/-- All values of a family on one open set `V`; the value is `0` where `V` is not contained in the
intersection. -/
noncomputable def onSet {n : ℕ} (f : ∀ i : Fin n → Fin m, F.sec (inter U i)) (V : Opens X)
    (i : Fin n → Fin m) : F.sec V := by
  classical exact if h : V ≤ inter U i then F.res h (f i) else 0

lemma onSet_of_le {n : ℕ} (f : ∀ i : Fin n → Fin m, F.sec (inter U i)) {V : Opens X}
    {i : Fin n → Fin m} (h : V ≤ inter U i) : onSet f V i = F.res h (f i) := dite_eq_left h

lemma alt_onSet {n : ℕ} {f : ∀ i : Fin (n + 1) → Fin m, F.sec (inter U i)} (hf : f ∈ C F U n)
    (V : Opens X) : Alt (onSet f V) := by
  constructor
  · intro i a b h
    by_cases hV : V ≤ inter U (i ∘ swap a b)
    · rw [onSet_of_le f hV, onSet_of_le f (hV.trans (inter_comp_le U i _)), hf.1 i a b h]
      simp
    · have hV' : ¬ V ≤ inter U i := fun h' => hV (h'.trans fun x hx =>
        mem_inter.2 fun k => mem_inter.1 hx _)
      simp [onSet, hV, hV']
  · intro i a b h e
    by_cases hV : V ≤ inter U i
    · rw [onSet_of_le f hV, hf.2 i a b h e, map_zero]
    · simp [onSet, hV]

lemma mem_C_of_alt {n : ℕ} {f : ∀ i : Fin (n + 1) → Fin m, F.sec (inter U i)}
    (h : ∀ V, ∃ g : (Fin (n + 1) → Fin m) → F.sec V, Alt g ∧
      ∀ i (hi : V ≤ inter U i), F.res hi (f i) = g i) : f ∈ C F U n := by
  constructor
  · intro i a b hab
    obtain ⟨g, hg, e⟩ := h (inter U (i ∘ swap a b))
    have e1 := e _ le_rfl
    rw [F.res_self] at e1
    rw [e1, e i (inter_comp_le U i _), hg.1 i a b hab]
  · intro i a b hab hi
    obtain ⟨g, hg, e⟩ := h (inter U i)
    have e1 := e _ le_rfl
    rw [F.res_self] at e1
    rw [e1, hg.2 i a b hab hi]

/-- The alternating sum of the restrictions, for arbitrary families. -/
def deltaFun {n : ℕ} (f : ∀ i : Fin n → Fin m, F.sec (inter U i)) (i : Fin (n + 1) → Fin m) :
    F.sec (inter U i) :=
  ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) • F.res (inter_removeNth_le U i k) (f (k.removeNth i))

lemma res_deltaFun {n : ℕ} (f : ∀ i : Fin n → Fin m, F.sec (inter U i)) {V : Opens X}
    (i : Fin (n + 1) → Fin m) (h : V ≤ inter U i) :
    F.res h (deltaFun f i) = altSum (onSet f V) i := by
  simp only [deltaFun, altSum, map_sum, map_zsmul, F.res_res]
  exact Finset.sum_congr rfl fun k _ => by
    rw [onSet_of_le f (h.trans (inter_removeNth_le U i k))]

variable (F U)

/-- The differential `δ : C^n → C^{n+1}`. -/
def δ (n : ℕ) : C F U n →+ C F U (n + 1) where
  toFun f := ⟨deltaFun f.1, mem_C_of_alt fun V =>
    ⟨_, (alt_onSet f.2 V).altSum, fun i hi => res_deltaFun f.1 i hi⟩⟩
  map_zero' := by ext i; simp [deltaFun]
  map_add' f g := by
    ext i
    simp [deltaFun, smul_add, Finset.sum_add_distrib]

/-- The formula for `δ`. -/
lemma δ_apply (n : ℕ) (f : C F U n) (i : Fin (n + 2) → Fin m) : (δ F U n f).1 i =
    ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • F.res (inter_removeNth_le U i k)
      (f.1 (k.removeNth i)) := rfl

/-- `δδ = 0`. -/
theorem δ_δ (n : ℕ) (f : C F U n) : δ F U (n + 1) (δ F U n f) = 0 := by
  ext i
  have h := res_deltaFun (deltaFun f.1) i le_rfl
  rw [F.res_self] at h
  refine h.trans (Eq.trans ?_ (altSum_altSum (onSet f.1 (inter U i)) i))
  simp only [altSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [onSet_of_le _ (inter_removeNth_le U i k), res_deltaFun]
  rfl

/-- The coboundaries `δ C^{n-1}` of degree `n`, with `C^{-1} = 0`. -/
def B : ∀ n, AddSubgroup (C F U n)
  | 0 => ⊥
  | n + 1 => (δ F U n).range

/-- The Čech cohomology group `Ȟ^n(U, F) = ker (δ | C^n) / δ C^{n-1}`. -/
abbrev H (n : ℕ) := (δ F U n).ker ⧸ (B F U n).addSubgroupOf (δ F U n).ker

/-! ### Degree 0 -/

variable {F U}

lemma le_inter_const (i : Fin m) {n : ℕ} : U i ≤ inter U (fun _ : Fin n => i) :=
  fun _ hx => mem_inter.2 fun _ => hx

/-- A cochain of degree `0` is a family of sections `g_i ∈ F(U_i)`. -/
def zeroCochain (g : ∀ i, F.sec (U i)) : C F U 0 :=
  ⟨fun i => F.res (inter_le U i 0) (g (i 0)),
    fun _ a b h => (h (Subsingleton.elim (α := Fin 1) a b)).elim,
    fun _ a b h => (h (Subsingleton.elim (α := Fin 1) a b)).elim⟩

lemma zeroCochain_surjective (f : C F U 0) : ∃ g : ∀ i, F.sec (U i), zeroCochain g = f := by
  refine ⟨fun i => F.res (le_inter_const i) (f.1 fun _ => i), ?_⟩
  ext i
  have e : (fun _ : Fin 1 => i 0) = i := by funext k; rw [Subsingleton.elim k 0]
  simp only [zeroCochain, F.res_res]
  rw [F.res_congr (W := fun i : Fin 1 → Fin m => inter U i) f.1 e _ le_rfl, F.res_self]

/-- The differential of a cochain of degree `0` is `g_j - g_i`. -/
lemma δ_zeroCochain (g : ∀ i, F.sec (U i)) (i : Fin 2 → Fin m) :
    (δ F U 0 (zeroCochain g)).1 i =
      F.res (inter_le U i 1) (g (i 1)) - F.res (inter_le U i 0) (g (i 0)) := by
  rw [δ_apply, Fin.sum_univ_two]
  simp only [zeroCochain, F.res_res]
  simp [Fin.removeNth, sub_eq_add_neg]
  rfl

lemma le_inter_pair (i j : Fin m) : U i ⊓ U j ≤ inter U ![i, j] :=
  fun x hx => mem_inter.2 fun k => by fin_cases k; exacts [hx.1, hx.2]

lemma inter_two_le (i : Fin 2 → Fin m) : inter U i ≤ U (i 0) ⊓ U (i 1) :=
  le_inf (inter_le U i 0) (inter_le U i 1)

/-- A family `g_i` is a cocycle iff `g_i = g_j` on `U_i ∩ U_j`. -/
lemma δ_zeroCochain_eq_zero_iff (g : ∀ i, F.sec (U i)) : δ F U 0 (zeroCochain g) = 0 ↔
    ∀ i j, F.res (inf_le_left : U i ⊓ U j ≤ U i) (g i) = F.res inf_le_right (g j) := by
  constructor
  · intro h i j
    have := congrArg (F.res (le_inter_pair i j)) (congrFun (congrArg Subtype.val h) ![i, j])
    rw [δ_zeroCochain, map_sub, F.res_res, F.res_res] at this
    exact (sub_eq_zero.1 (this.trans (map_zero _))).symm
  · intro h
    ext i
    rw [δ_zeroCochain]
    have := congrArg (F.res (inter_two_le i)) (h (i 0) (i 1))
    rw [F.res_res, F.res_res] at this
    exact sub_eq_zero.2 this.symm

/-- A global section gives a cocycle of degree `0`. -/
def globalCocycle (F : Presheaf X) (U : Fin m → Opens X) : F.sec ⊤ →+ (δ F U 0).ker where
  toFun s := ⟨zeroCochain fun _ => F.res le_top s, AddMonoidHom.mem_ker.2 <|
    (δ_zeroCochain_eq_zero_iff _).2 fun i j => by simp⟩
  map_zero' := by ext i; simp [zeroCochain]
  map_add' s t := by ext i; simp [zeroCochain]

/-- `Ȟ^0(U, F) = F(X)` for a sheaf and a cover. -/
theorem globalCocycle_bijective (hF : F.IsSheaf) (hU : ⨆ i, U i = ⊤) :
    Function.Bijective (globalCocycle F U) := by
  constructor
  · intro s t h
    refine hF.ext (fun i => (le_top : U i ≤ ⊤)) hU.ge fun i => ?_
    have := congrFun (congrArg (fun z => z.1.1) h) (fun _ => i)
    simpa [globalCocycle, zeroCochain] using congrArg (F.res (le_inter_const i)) this
  · rintro ⟨f, hf⟩
    obtain ⟨g, rfl⟩ := zeroCochain_surjective f
    obtain ⟨t, ht⟩ := hF.glue (fun i => (le_top : U i ≤ ⊤)) hU.ge g
      ((δ_zeroCochain_eq_zero_iff g).1 hf)
    refine ⟨t, Subtype.ext ?_⟩
    change zeroCochain (fun i => F.res (le_top : U i ≤ ⊤) t) = zeroCochain g
    congr 1
    funext i
    exact ht i

lemma B_zero : (⊥ : AddSubgroup (δ F U 0).ker) = (B F U 0).addSubgroupOf (δ F U 0).ker := by
  simp [B]

/-- The isomorphism `F(X) ≅ Ȟ^0(U, F)`. -/
noncomputable def H0Equiv (hF : F.IsSheaf) (hU : ⨆ i, U i = ⊤) : F.sec ⊤ ≃+ H F U 0 :=
  (AddEquiv.ofBijective _ (globalCocycle_bijective hF hU)).trans
    ((QuotientAddGroup.quotientBot (G := (δ F U 0).ker)).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq B_zero))

/-! ### Degree 1 -/

/-- Families `f_{ij} ∈ F(U_i ∩ U_j)` with `f_{ij} + f_{jk} = f_{ik}` on `U_i ∩ U_j ∩ U_k`. -/
def Z1 (F : Presheaf X) (U : Fin m → Opens X) :
    AddSubgroup (∀ i j : Fin m, F.sec (U i ⊓ U j)) where
  carrier := {f | ∀ i j k,
    F.res (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) :
        U i ⊓ U j ⊓ U k ≤ U i ⊓ U j) (f i j)
      + F.res (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (f j k)
      = F.res (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (f i k)}
  zero_mem' := fun i j k => by simp
  add_mem' := fun {f g} hf hg i j k => by
    simp only [Pi.add_apply, map_add, ← hf i j k, ← hg i j k]; abel
  neg_mem' := fun {f} hf i j k => by
    simp only [Pi.neg_apply, map_neg, ← hf i j k]; abel

/-- The cocycle rule on any open set inside the triple intersection. -/
lemma Z1.rule {f : ∀ i j : Fin m, F.sec (U i ⊓ U j)} (hf : f ∈ Z1 F U) {i j k : Fin m}
    {V : Opens X} (h1 : V ≤ U i ⊓ U j) (h2 : V ≤ U j ⊓ U k) (h3 : V ≤ U i ⊓ U k) :
    F.res h1 (f i j) + F.res h2 (f j k) = F.res h3 (f i k) := by
  have := congrArg (F.res (le_inf h1 (h2.trans inf_le_right) : V ≤ U i ⊓ U j ⊓ U k)) (hf i j k)
  simpa using this

lemma Z1.self {f : ∀ i j : Fin m, F.sec (U i ⊓ U j)} (hf : f ∈ Z1 F U) (i : Fin m) :
    f i i = 0 := by
  have := Z1.rule hf (i := i) (j := i) (k := i) le_rfl le_rfl le_rfl
  simpa using this

lemma Z1.symm {f : ∀ i j : Fin m, F.sec (U i ⊓ U j)} (hf : f ∈ Z1 F U) {i j : Fin m}
    {V : Opens X} (h1 : V ≤ U i ⊓ U j) (h2 : V ≤ U j ⊓ U i) :
    F.res h2 (f j i) = -F.res h1 (f i j) := by
  have := Z1.rule hf h1 h2 (h1.trans (le_inf inf_le_left inf_le_left))
  rw [Z1.self hf i, map_zero] at this
  exact eq_neg_of_add_eq_zero_right this

/-- The cochain of degree `1` of a family `f_{ij}`. -/
def oneFun (f : ∀ i j : Fin m, F.sec (U i ⊓ U j)) (i : Fin 2 → Fin m) : F.sec (inter U i) :=
  F.res (inter_two_le i) (f (i 0) (i 1))

/-- Values of a family of pairs under equal indices. -/
lemma res_pair_congr (f : ∀ i j : Fin m, F.sec (U i ⊓ U j)) {i j i' j' : Fin m} (hi : i = i')
    (hj : j = j') {V : Opens X} (h : V ≤ U i ⊓ U j) (k : V ≤ U i' ⊓ U j') :
    F.res h (f i j) = F.res k (f i' j') := by subst hi; subst hj; rfl

lemma oneFun_mem {f : ∀ i j : Fin m, F.sec (U i ⊓ U j)} (hf : f ∈ Z1 F U) :
    oneFun f ∈ C F U 1 := by
  constructor
  · intro i a b hab
    have hs : swap a b = swap (0 : Fin 2) 1 := by
      fin_cases a <;> fin_cases b <;> simp_all [swap_comm]
    have h0 : (i ∘ swap a b) 0 = i 1 := by simp [hs]
    have h1 : (i ∘ swap a b) 1 = i 0 := by simp [hs]
    have hV : inter U (i ∘ swap a b) ≤ U (i 0) ⊓ U (i 1) :=
      (inter_comp_le U i _).trans (inter_two_le i)
    simp only [oneFun, F.res_res]
    rw [res_pair_congr f h0 h1 _ (hV.trans (le_inf inf_le_right inf_le_left))]
    exact Z1.symm hf _ _
  · intro i a b hab h
    have h01 : i 0 = i 1 := by fin_cases a <;> fin_cases b <;> simp_all
    rw [oneFun, res_pair_congr f rfl h01.symm _ ((inter_le U i 0).trans (le_inf le_rfl le_rfl)),
      Z1.self hf, map_zero]

/-- The differential of a cochain of degree `1`. -/
lemma δ_one (f : ∀ i j : Fin m, F.sec (U i ⊓ U j)) (hf : oneFun f ∈ C F U 1)
    (i : Fin 3 → Fin m) : (δ F U 1 ⟨oneFun f, hf⟩).1 i =
      F.res (le_inf (inter_le U i 1) (inter_le U i 2)) (f (i 1) (i 2))
      - F.res (le_inf (inter_le U i 0) (inter_le U i 2)) (f (i 0) (i 2))
      + F.res (le_inf (inter_le U i 0) (inter_le U i 1)) (f (i 0) (i 1)) := by
  rw [δ_apply, Fin.sum_univ_three]
  simp only [oneFun, F.res_res]
  simp [Fin.removeNth, sub_eq_add_neg]
  rfl

lemma oneFun_ker {f : ∀ i j : Fin m, F.sec (U i ⊓ U j)} (hf : f ∈ Z1 F U) :
    δ F U 1 ⟨oneFun f, oneFun_mem hf⟩ = 0 := by
  ext i
  rw [δ_one, ← Z1.rule hf (le_inf (inter_le U i 0) (inter_le U i 1))
    (le_inf (inter_le U i 1) (inter_le U i 2)) (le_inf (inter_le U i 0) (inter_le U i 2))]
  simp

/-- The families in `Z1` as cocycles of degree `1`. -/
def oneCocycle (F : Presheaf X) (U : Fin m → Opens X) : Z1 F U →+ (δ F U 1).ker where
  toFun f := ⟨⟨oneFun f.1, oneFun_mem f.2⟩, oneFun_ker f.2⟩
  map_zero' := by ext i; simp [oneFun]
  map_add' s t := by ext i; simp [oneFun]

/-- Cocycles of degree `1` are the same as the families `f_{ij}` with `f_{ij} + f_{jk} = f_{ik}`. -/
theorem oneCocycle_bijective (F : Presheaf X) (U : Fin m → Opens X) :
    Function.Bijective (oneCocycle F U) := by
  constructor
  · intro f g h
    apply Subtype.ext
    funext i j
    have := congrFun (congrArg (fun z => z.1.1) h) ![i, j]
    have := congrArg (F.res (le_inter_pair i j)) this
    simp only [oneCocycle, oneFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk, F.res_res] at this
    exact (F.res_self le_rfl _).symm.trans (this.trans (F.res_self le_rfl _))
  · rintro ⟨f, hf⟩
    have e : oneFun (fun i j => F.res (le_inter_pair i j) (f.1 ![i, j])) = f.1 := by
      funext i
      have e : ![i 0, i 1] = i := by funext k; fin_cases k <;> rfl
      simp only [oneFun, F.res_res]
      rw [F.res_congr (W := fun i : Fin 2 → Fin m => inter U i) f.1 e _ le_rfl, F.res_self]
    have hm : oneFun (fun i j => F.res (le_inter_pair i j) (f.1 ![i, j])) ∈ C F U 1 := by
      rw [e]; exact f.2
    have hf' : (⟨oneFun (fun i j => F.res (le_inter_pair i j) (f.1 ![i, j])), hm⟩ : C F U 1) = f :=
      Subtype.ext e
    refine ⟨⟨fun i j => F.res (le_inter_pair i j) (f.1 ![i, j]), fun i j k => ?_⟩,
      Subtype.ext hf'⟩
    have h := congrFun (congrArg Subtype.val ((congrArg (δ F U 1) hf').trans hf)) ![i, j, k]
    rw [δ_one] at h
    have hV : U i ⊓ U j ⊓ U k ≤ inter U ![i, j, k] := fun x hx => mem_inter.2 fun l => by
      fin_cases l; exacts [hx.1.1, hx.1.2, hx.2]
    have h' := congrArg (F.res hV) h
    simp only [map_add, map_sub, F.res_res] at h' ⊢
    have h2 := h'.trans (map_zero (F.res hV))
    rw [sub_add_eq_add_sub, sub_eq_zero] at h2
    rw [add_comm]
    exact h2

/-- The class in `Ȟ^1` of a cocycle `f_{ij}`. -/
def cls (F : Presheaf X) (U : Fin m → Opens X) : Z1 F U →+ H F U 1 :=
  (QuotientAddGroup.mk' _).comp (oneCocycle F U)

theorem cls_surjective (F : Presheaf X) (U : Fin m → Opens X) : Function.Surjective (cls F U) :=
  (QuotientAddGroup.mk'_surjective _).comp (oneCocycle_bijective F U).2

/-- The class of `f` is `0` iff `f_{ij} = g_j - g_i` with `g_i ∈ F(U_i)`. -/
theorem cls_eq_zero_iff (f : Z1 F U) : cls F U f = 0 ↔
    ∃ g : ∀ i, F.sec (U i), ∀ i j, f.1 i j = F.res inf_le_right (g j) - F.res inf_le_left (g i) := by
  have h0 : cls F U f = 0 ↔ (oneCocycle F U f).1 ∈ (δ F U 0).range :=
    QuotientAddGroup.eq_zero_iff _
  rw [h0]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨g, rfl⟩ := zeroCochain_surjective c
    refine ⟨g, fun i j => ?_⟩
    have := congrArg (F.res (le_inter_pair i j)) (congrFun (congrArg Subtype.val hc) ![i, j])
    rw [δ_zeroCochain] at this
    simp only [oneCocycle, oneFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk, F.res_res, map_sub] at this
    exact (F.res_self le_rfl _).symm.trans this.symm
  · rintro ⟨g, hg⟩
    refine ⟨zeroCochain g, ?_⟩
    ext i
    rw [δ_zeroCochain]
    simp [oneCocycle, oneFun, hg]

theorem cls_eq_iff (f f' : Z1 F U) : cls F U f = cls F U f' ↔
    ∃ g : ∀ i, F.sec (U i), ∀ i j,
      f.1 i j - f'.1 i j = F.res inf_le_right (g j) - F.res inf_le_left (g i) := by
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero_iff]; rfl

end Arche.Lessons.Sheaves
