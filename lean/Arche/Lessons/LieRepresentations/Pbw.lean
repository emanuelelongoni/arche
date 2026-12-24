import Arche.Lessons.LieRepresentations.Enveloping
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.TensorAlgebra.Basis

namespace Arche.Lessons.LieRepresentations.Pbw

open Module Enveloping

section Words
variable {ι : Type*} [LinearOrder ι]

/-- The number of inversions of a word. -/
def inv : List ι → ℕ
  | [] => 0
  | a :: l => l.countP (· < a) + inv l

/-- An exchange of two neighbours in the wrong order removes one inversion. -/
lemma inv_swap (u v : List ι) {i j : ι} (h : j < i) :
    inv (u ++ i :: j :: v) = inv (u ++ j :: i :: v) + 1 := by
  induction u with
  | nil =>
    simp only [List.nil_append, inv, List.countP_cons, h, not_lt_of_gt h, decide_true,
      decide_false, ite_true, Bool.false_eq_true, ite_false]
    omega
  | cons a u ih =>
    have p : (u ++ i :: j :: v).Perm (u ++ j :: i :: v) := .append_left u (.swap j i v)
    simp only [List.cons_append, inv, ih, p.countP_eq]
    omega

/-- A word that is not ordered has two neighbours in the wrong order. -/
lemma descent (w : List ι) (h : ¬ w.Pairwise (· ≤ ·)) :
    ∃ u i j v, j < i ∧ w = u ++ i :: j :: v := by
  induction w with
  | nil => exact (h .nil).elim
  | cons a w ih =>
    by_cases hw : w.Pairwise (· ≤ ·)
    · cases w with
      | nil => exact (h (List.pairwise_singleton _ _)).elim
      | cons c w =>
        refine ⟨[], a, c, w, ?_, rfl⟩
        by_contra hc
        push Not at hc
        refine h (List.pairwise_cons.mpr ⟨fun x hx => ?_, hw⟩)
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact hc.trans ((List.pairwise_cons.mp hw).1 x hx)
    · obtain ⟨u, i, j, v, hij, rfl⟩ := ih hw
      exact ⟨a :: u, i, j, v, hij, rfl⟩

/-- An ordered word has no two neighbours in the wrong order. -/
lemma ordered (u v : List ι) {i j : ι} (h : j < i) :
    ¬ (u ++ i :: j :: v).Pairwise (· ≤ ·) := fun p =>
  not_le_of_gt h ((List.pairwise_cons.mp (List.pairwise_append.mp p).2.1).1 j
    List.mem_cons_self)

/-- `w'` is shorter than `w`, or has the same length and fewer inversions. -/
def Below (w' w : List ι) : Prop :=
  w'.length < w.length ∨ w'.length = w.length ∧ inv w' < inv w

lemma below_wf : WellFounded (Below (ι := ι)) := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) fun w : List ι =>
    (w.length, inv w)) (fun {w' w} h => ?_) (InvImage.wf _ (WellFoundedRelation.wf (α := ℕ ×ₗ ℕ)))
  rcases h with h | ⟨h, h'⟩
  · exact Prod.Lex.left _ _ h
  · change Prod.Lex _ _ (w'.length, inv w') (w.length, inv w)
    rw [h]
    exact Prod.Lex.right _ h'

lemma below_swap (u v : List ι) {i j : ι} (h : j < i) :
    Below (u ++ j :: i :: v) (u ++ i :: j :: v) :=
  .inr ⟨by simp, by rw [inv_swap u v h]; omega⟩

lemma below_short (u v : List ι) (i j k : ι) : Below (u ++ k :: v) (u ++ i :: j :: v) :=
  .inl (by simp)

end Words

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LinearOrder ι]
  (b : Basis ι K L)

/-- The word `x_{i₁} ⋯ x_{i_k}` in the tensor algebra. -/
noncomputable def word (w : List ι) : TensorAlgebra K L := (w.map fun i => TensorAlgebra.ι K (b i)).prod

/-- The words form a basis of the tensor algebra. -/
noncomputable def words : Basis (List ι) K (TensorAlgebra K L) :=
  b.tensorAlgebra.reindex FreeMonoid.toListEquiv

omit [LinearOrder ι] in
lemma words_apply (w : List ι) : words b w = word b w := by
  rw [words, Basis.reindex_apply, Basis.tensorAlgebra, Basis.map_apply]
  change (TensorAlgebra.equivFreeAlgebra b).symm (FreeAlgebra.basisFreeMonoid K ι (.ofList w)) = _
  rw [show FreeAlgebra.basisFreeMonoid K ι (.ofList w) = (w.map (FreeAlgebra.ι K)).prod by
    simp only [FreeAlgebra.basisFreeMonoid, Basis.map_apply, Finsupp.coe_basisSingleOne]
    change MonoidAlgebra.lift K (FreeAlgebra K ι) (FreeMonoid ι)
      (FreeMonoid.lift (FreeAlgebra.ι K)) (MonoidAlgebra.single (.ofList w) 1) = _
    rw [MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_apply], map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ =>
    TensorAlgebra.equivFreeAlgebra_symm_ι b i)

open Classical in
/-- Step 3. The value of a word: exchange one chosen pair of neighbours in the wrong order. -/
noncomputable def N (w : List ι) : TensorAlgebra K L :=
  if h : ∃ p : List ι × ι × ι × List ι, p.2.2.1 < p.2.1 ∧ w = p.1 ++ p.2.1 :: p.2.2.1 :: p.2.2.2
  then
    N (h.choose.1 ++ h.choose.2.2.1 :: h.choose.2.1 :: h.choose.2.2.2) +
      (b.repr ⁅b h.choose.2.1, b h.choose.2.2.1⁆).sum fun k a =>
        a • N (h.choose.1 ++ k :: h.choose.2.2.2)
  else word b w
termination_by below_wf.wrap w
decreasing_by
  · have t := below_swap h.choose.1 h.choose.2.2.2 h.choose_spec.1
    rwa [← h.choose_spec.2] at t
  · have t := below_short h.choose.1 h.choose.2.2.2 h.choose.2.1 h.choose.2.2.1 k
    rwa [← h.choose_spec.2] at t

/-- `N(u x v)` for an element `x` of `L`, as a linear map in `x`. -/
noncomputable def E (u v : List ι) : L →ₗ[K] TensorAlgebra K L :=
  b.constr K fun k => N b (u ++ k :: v)

/-- `N(u x m y v)` for elements `x` and `y` of `L`, as a bilinear map. -/
noncomputable def F (u m v : List ι) : L →ₗ[K] L →ₗ[K] TensorAlgebra K L :=
  b.constr K fun k => E b (u ++ k :: m) v

lemma E_basis (u v : List ι) (k : ι) : E b u v (b k) = N b (u ++ k :: v) :=
  b.constr_basis K _ k

lemma F_left (u m v : List ι) (k : ι) (y : L) : F b u m v (b k) y = E b (u ++ k :: m) v y :=
  LinearMap.congr_fun (b.constr_basis K _ k) y

lemma F_right (u m v : List ι) (k : ι) (x : L) : F b u m v x (b k) = E b u (m ++ k :: v) x := by
  have e : (F b u m v).flip (b k) = E b u (m ++ k :: v) := by
    refine b.ext fun i => ?_
    rw [LinearMap.flip_apply, F_left, E_basis, E_basis]
    simp
  exact LinearMap.congr_fun e x

/-- The value of the rule (2) at a chosen place. -/
noncomputable def value (u : List ι) (i j : ι) (v : List ι) : TensorAlgebra K L :=
  N b (u ++ j :: i :: v) + E b u v ⁅b i, b j⁆

lemma N_ordered {w : List ι} (h : w.Pairwise (· ≤ ·)) : N b w = word b w := by
  rw [N, dite_eq_right]
  rintro ⟨⟨u, i, j, v⟩, hij, rfl⟩
  exact ordered u v hij h

lemma N_chosen {w : List ι} (h : ∃ u i j v, j < i ∧ w = u ++ i :: j :: v) :
    ∃ u i j v, j < i ∧ w = u ++ i :: j :: v ∧ N b w = value b u i j v := by
  have h' : ∃ p : List ι × ι × ι × List ι,
      p.2.2.1 < p.2.1 ∧ w = p.1 ++ p.2.1 :: p.2.2.1 :: p.2.2.2 := by
    obtain ⟨u, i, j, v, t⟩ := h
    exact ⟨(u, i, j, v), t⟩
  refine ⟨h'.choose.1, h'.choose.2.1, h'.choose.2.2.1, h'.choose.2.2.2, h'.choose_spec.1,
    h'.choose_spec.2, ?_⟩
  rw [N, dite_eq_left h', value, E, Basis.constr_apply]

/-- The rule (2) holds for the word `w` at every place. -/
def Rule (w : List ι) : Prop := ∀ u i j v, j < i → w = u ++ i :: j :: v → N b w = value b u i j v

/-- Step 3. The rule (1) for words of one length follows from the rule (2). -/
lemma rule_one (u v : List ι)
    (h : ∀ w : List ι, w.length = u.length + v.length + 2 → Rule b w) (x y : L) :
    F b u [] v x y - F b u [] v y x = E b u v ⁅x, y⁆ := by
  let D : L →ₗ[K] L →ₗ[K] TensorAlgebra K L :=
    LinearMap.mk₂ K (fun x y => E b u v ⁅x, y⁆) (by simp) (by simp) (by simp) (by simp)
  suffices e : F b u [] v - (F b u [] v).flip = D from LinearMap.congr_fun₂ e x y
  refine b.ext fun i => b.ext fun j => ?_
  change F b u [] v (b i) (b j) - F b u [] v (b j) (b i) = E b u v ⁅b i, b j⁆
  rw [F_left, F_left, E_basis, E_basis]
  simp only [List.append_assoc, List.singleton_append]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [h _ (by simp; omega) u j i v hij rfl, value, ← lie_skew (b i), map_neg]
    abel
  · simp
  · rw [h _ (by simp; omega) u i j v hij rfl, value]
    abel

/-- Step 4. Two places without a common letter give the same value. -/
lemma far (u m v : List ι) {i j k l : ι} (hij : j < i) (hkl : l < k)
    (h : ∀ w, Below w (u ++ i :: j :: m ++ k :: l :: v) → Rule b w) :
    value b u i j (m ++ k :: l :: v) = value b (u ++ i :: j :: m) k l v := by
  -- The two exchanges in the words that have one exchange already.
  have e₁ : N b (u ++ j :: i :: (m ++ k :: l :: v)) = value b (u ++ j :: i :: m) k l v := by
    refine h _ ?_ _ k l v hkl (by simp)
    have t := below_swap u (m ++ k :: l :: v) hij
    simpa using t
  have e₂ : N b (u ++ i :: j :: m ++ l :: k :: v) = value b u i j (m ++ l :: k :: v) := by
    refine h _ (below_swap (u ++ i :: j :: m) v hkl) u i j _ hij (by simp)
  -- The rule (1) for the shorter words.
  have s₁ (x : L) : E b u (m ++ k :: l :: v) x - E b u (m ++ l :: k :: v) x =
      F b u m v x ⁅b k, b l⁆ := by
    suffices e : E b u (m ++ k :: l :: v) - E b u (m ++ l :: k :: v) =
      (F b u m v).flip ⁅b k, b l⁆ from LinearMap.congr_fun e x
    refine b.ext fun t => ?_
    rw [LinearMap.sub_apply, LinearMap.flip_apply, F_left, E_basis, E_basis]
    have r := h (u ++ t :: m ++ k :: l :: v) (.inl (by simp)) (u ++ t :: m) k l v hkl rfl
    simp only [value, List.append_assoc, List.cons_append] at r ⊢
    rw [r]
    abel
  have s₂ (y : L) : E b (u ++ i :: j :: m) v y - E b (u ++ j :: i :: m) v y =
      F b u m v ⁅b i, b j⁆ y := by
    suffices e : E b (u ++ i :: j :: m) v - E b (u ++ j :: i :: m) v =
      F b u m v ⁅b i, b j⁆ from LinearMap.congr_fun e y
    refine b.ext fun t => ?_
    rw [LinearMap.sub_apply, F_right, E_basis, E_basis]
    have r := h (u ++ i :: j :: (m ++ t :: v)) (.inl (by simp)) u i j (m ++ t :: v) hij rfl
    simp only [value, List.append_assoc, List.cons_append] at r ⊢
    rw [r]
    abel
  have d₁ := s₁ ⁅b i, b j⁆
  have d₂ := s₂ ⁅b k, b l⁆
  rw [value, value, e₁, e₂, value, value, ← sub_eq_zero]
  simp only [List.append_assoc, List.cons_append] at *
  rw [← d₂, sub_eq_sub_iff_add_eq_add] at d₁
  rw [sub_eq_zero, add_assoc, add_assoc, add_right_inj]
  exact (add_comm _ _).trans (d₁.trans (add_comm _ _))

/-- Step 5. Two overlapping places give the same value, by the Jacobi identity. -/
lemma overlap (u v : List ι) {i j l : ι} (hij : j < i) (hjl : l < j)
    (h : ∀ w, Below w (u ++ i :: j :: l :: v) → Rule b w) :
    value b u i j (l :: v) = value b (u ++ [i]) j l v := by
  have hil := hjl.trans hij
  have b₁ : Below (u ++ j :: i :: l :: v) (u ++ i :: j :: l :: v) := below_swap u (l :: v) hij
  have b₂ : Below (u ++ i :: l :: j :: v) (u ++ i :: j :: l :: v) := by
    simpa using below_swap (u ++ [i]) v hjl
  have tr {w w' w'' : List ι} (p : Below w w') (q : Below w' w'') : Below w w'' := by
    unfold Below at *
    omega
  have b₃ : Below (u ++ j :: l :: i :: v) (u ++ j :: i :: l :: v) := by
    simpa using below_swap (u ++ [j]) v hil
  have b₄ : Below (u ++ l :: i :: j :: v) (u ++ i :: l :: j :: v) := below_swap u (j :: v) hil
  have e₁ := h _ b₁ (u ++ [j]) i l v hil (by simp)
  have e₂ := h _ (tr b₃ b₁) u j l (i :: v) hjl rfl
  have e₃ := h _ b₂ u i l (j :: v) hil rfl
  have e₄ := h _ (tr b₄ b₂) (u ++ [l]) i j v hij (by simp)
  have one := rule_one b u v fun w hw => h w (.inl (by simp; omega))
  have jac : ⁅⁅b j, b l⁆, b i⁆ + ⁅b j, ⁅b i, b l⁆⁆ + ⁅⁅b i, b j⁆, b l⁆ = 0 := by
    have t := lie_jacobi (b i) (b j) (b l)
    have t₁ : ⁅⁅b j, b l⁆, b i⁆ = -⁅b i, ⁅b j, b l⁆⁆ := (lie_skew _ _).symm
    have t₂ : ⁅b j, ⁅b i, b l⁆⁆ = -⁅b j, ⁅b l, b i⁆⁆ := by rw [← lie_skew (b i), lie_neg]
    have t₃ : ⁅⁅b i, b j⁆, b l⁆ = -⁅b l, ⁅b i, b j⁆⁆ := (lie_skew _ _).symm
    rw [t₁, t₂, t₃, ← neg_add, ← neg_add, t, neg_zero]
  have z := congrArg (E b u v) jac
  rw [map_add, map_add, map_zero, ← one, ← one, ← one] at z
  have r (k : ι) (x : L) : F b u [] v x (b k) = E b u (k :: v) x := F_right b u [] v k x
  have s (k : ι) (x : L) : F b u [] v (b k) x = E b (u ++ [k]) v x := F_left b u [] v k x
  simp only [r, s] at z
  simp only [value, List.append_assoc, List.cons_append, List.nil_append] at *
  rw [e₁, e₂, e₃, e₄, ← sub_eq_zero, ← z]
  abel

/-- Steps 3 to 5. The value does not depend on the place. -/
lemma rule (w : List ι) : Rule b w := by
  refine below_wf.induction (C := Rule b) w fun w ih => ?_
  · intro u i j v hij hw
    obtain ⟨u', i', j', v', hij', hw', e⟩ := N_chosen b ⟨u, i, j, v, hij, hw⟩
    rw [e]
    subst hw
    -- Two places of the same word, the first one not to the right of the second one.
    have key (p a c q p' a' c' q') (h₁ : c < a) (h₂ : c' < a')
        (t : p ++ a :: c :: q = p' ++ a' :: c' :: q')
        (ih : ∀ w, Below w (p ++ a :: c :: q) → Rule b w)
        (d : List ι) (hd : p' = p ++ d) (hq : a :: c :: q = d ++ a' :: c' :: q') :
        value b p a c q = value b p' a' c' q' := by
      subst hd
      match d with
      | [] =>
        simp only [List.nil_append, List.cons.injEq] at hq
        obtain ⟨rfl, rfl, rfl⟩ := hq
        rw [List.append_nil]
      | [x] =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hq
        obtain ⟨rfl, rfl, rfl⟩ := hq
        exact overlap b p q' h₁ h₂ ih
      | x :: y :: m =>
        simp only [List.cons_append, List.cons.injEq] at hq
        obtain ⟨rfl, rfl, rfl⟩ := hq
        exact far b p m q' h₁ h₂ fun w hw => ih w (by simpa using hw)
    rcases List.append_eq_append_iff.mp hw' with ⟨d, hd, hq⟩ | ⟨d, hd, hq⟩
    · exact (key _ _ _ _ _ _ _ _ hij hij' hw' ih d hd hq).symm
    · exact key _ _ _ _ _ _ _ _ hij' hij hw'.symm (hw' ▸ ih) d hd hq

/-- Step 2. The linear map `N : T(L) → T(L)`. -/
noncomputable def sorting : TensorAlgebra K L →ₗ[K] TensorAlgebra K L := (words b).constr K (N b)

lemma sorting_word (w : List ι) : sorting b (word b w) = N b w := by
  rw [← words_apply]
  exact (words b).constr_basis K _ w

omit [LinearOrder ι] in
lemma word_append (u v : List ι) : word b (u ++ v) = word b u * word b v := by simp [word]

omit [LinearOrder ι] in
lemma word_cons (i : ι) (v : List ι) :
    word b (i :: v) = TensorAlgebra.ι K (b i) * word b v := by simp [word]

/-- `N(u x v)` for words `u`, `v` and an element `x` of `L`. -/
lemma sorting_one (u v : List ι) (x : L) :
    sorting b (word b u * TensorAlgebra.ι K x * word b v) = E b u v x := by
  let f : L →ₗ[K] TensorAlgebra K L := sorting b ∘ₗ LinearMap.mulRight K (word b v) ∘ₗ
    LinearMap.mulLeft K (word b u) ∘ₗ TensorAlgebra.ι K
  suffices e : f = E b u v from LinearMap.congr_fun e x
  refine b.ext fun k => ?_
  change sorting b (word b u * TensorAlgebra.ι K (b k) * word b v) = _
  rw [E_basis, ← sorting_word, word_append, word_cons, mul_assoc]

/-- `N(u x y v)` for words `u`, `v` and elements `x`, `y` of `L`. -/
lemma sorting_two (u v : List ι) (x y : L) :
    sorting b (word b u * (TensorAlgebra.ι K x * TensorAlgebra.ι K y) * word b v) =
      F b u [] v x y := by
  let f : L →ₗ[K] TensorAlgebra K L := sorting b ∘ₗ
    LinearMap.mulRight K (TensorAlgebra.ι K y * word b v) ∘ₗ
    LinearMap.mulLeft K (word b u) ∘ₗ TensorAlgebra.ι K
  suffices e : f = (F b u [] v).flip y by
    have t := LinearMap.congr_fun e x
    change sorting b (word b u * TensorAlgebra.ι K x * (TensorAlgebra.ι K y * word b v)) =
      F b u [] v x y at t
    rw [← t]
    simp only [mul_assoc]
  refine b.ext fun k => ?_
  change sorting b (word b u * TensorAlgebra.ι K (b k) * (TensorAlgebra.ι K y * word b v)) =
    F b u [] v (b k) y
  rw [F_left, ← sorting_one, word_append, word_cons]
  simp [word, mul_assoc]

/-- Step 6. The rule (1): `N` is zero on `u (xy - yx - [x,y]) w`. -/
lemma sorting_generator (a c : TensorAlgebra K L) (x y : L) :
    sorting b (a * (TensorAlgebra.ι K x * TensorAlgebra.ι K y -
      TensorAlgebra.ι K y * TensorAlgebra.ι K x - TensorAlgebra.ι K ⁅x, y⁆) * c) = 0 := by
  set g := TensorAlgebra.ι K x * TensorAlgebra.ι K y -
    TensorAlgebra.ι K y * TensorAlgebra.ι K x - TensorAlgebra.ι K ⁅x, y⁆ with hg
  have ww (u v : List ι) : sorting b (word b u * g * word b v) = 0 := by
    rw [hg]
    simp only [mul_sub, sub_mul, map_sub]
    rw [sorting_two, sorting_two, sorting_one, rule_one b u v fun w _ => rule b w, sub_self]
  have wc (u : List ι) : sorting b (word b u * g * c) = 0 := by
    suffices e : sorting b ∘ₗ LinearMap.mulLeft K (word b u * g) = 0 from LinearMap.congr_fun e c
    refine (words b).ext fun v => ?_
    rw [words_apply]
    exact ww u v
  suffices e : sorting b ∘ₗ LinearMap.mulRight K (g * c) = 0 by
    have t := LinearMap.congr_fun e a
    rw [mul_assoc]
    exact t
  refine (words b).ext fun u => ?_
  rw [words_apply]
  change sorting b (word b u * (g * c)) = 0
  rw [← mul_assoc]
  exact wc u

/-- Step 2. The map `N` is zero on the ideal `J`. -/
lemma sorting_zero {t : TensorAlgebra K L} (ht : t ∈ J K L) : sorting b t = 0 := by
  let Z : TwoSidedIdeal (TensorAlgebra K L) := TwoSidedIdeal.mk'
    {t | ∀ a c, sorting b (a * t * c) = 0} (fun a c => by simp)
    (fun hx hy a c => by rw [mul_add, add_mul, map_add, hx, hy, add_zero])
    (fun hx a c => by rw [mul_neg, neg_mul, map_neg, hx, neg_zero])
    (fun {x y} hy a c => by rw [← mul_assoc]; exact hy _ _)
    (fun {x y} hx a c => by rw [← mul_assoc, mul_assoc (a * x)]; exact hx _ _)
  have le : J K L ≤ Z := by
    apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun a c => sorting_generator b a c x y
  have t' := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (le ht) 1 1
  rwa [one_mul, mul_one] at t'

/-- The ordered words. -/
abbrev Ordered (ι : Type*) [LinearOrder ι] := {w : List ι // w.Pairwise (· ≤ ·)}

/-- Steps 2 and 6. The ordered products are linearly independent in `U(L)`. -/
lemma independent : LinearIndependent K fun w : Ordered ι => proj K L (word b w) := by
  rw [linearIndependent_iff]
  intro l hl
  have e : proj K L (Finsupp.linearCombination K (fun w : Ordered ι => word b w) l) = 0 := by
    rw [← hl]
    exact Finsupp.apply_linearCombination K (proj K L).toLinearMap _ l
  have z := sorting_zero b (proj_eq_zero.mp e)
  rw [Finsupp.apply_linearCombination] at z
  have ind : LinearIndependent K fun w : Ordered ι => word b w := by
    have t := (words b).linearIndependent.comp (Subtype.val : Ordered ι → List ι)
      Subtype.val_injective
    convert t using 2 with w
    exact (words_apply b w).symm
  refine linearIndependent_iff.mp ind l ?_
  have fixed : (fun w : Ordered ι => word b w) = sorting b ∘ fun w : Ordered ι => word b w :=
    funext fun w => ((sorting_word b w).trans (N_ordered b w.property)).symm
  rw [fixed]
  exact z

/-- Step 1. Every word is a combination of ordered words in `U(L)`. -/
lemma word_mem (w : List ι) : proj K L (word b w) ∈
    Submodule.span K (Set.range fun w : Ordered ι => proj K L (word b w)) := by
  set S := Submodule.span K (Set.range fun w : Ordered ι => proj K L (word b w))
  refine below_wf.induction (C := fun w => proj K L (word b w) ∈ S) w fun w ih => ?_
  by_cases hw : w.Pairwise (· ≤ ·)
  · exact Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
  obtain ⟨u, i, j, v, hij, rfl⟩ := descent w hw
  have short (x : L) : proj K L (word b u * TensorAlgebra.ι K x * word b v) ∈ S := by
    let f : L →ₗ[K] U K L := (proj K L).toLinearMap ∘ₗ LinearMap.mulRight K (word b v) ∘ₗ
      LinearMap.mulLeft K (word b u) ∘ₗ TensorAlgebra.ι K
    suffices h : ⊤ ≤ S.comap f from h (Submodule.mem_top (x := x))
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change proj K L (word b u * TensorAlgebra.ι K (b k) * word b v) ∈ S
    have t := ih _ (below_short u v i j k)
    rwa [word_append, word_cons, ← mul_assoc] at t
  have e : proj K L (word b (u ++ i :: j :: v)) = proj K L (word b (u ++ j :: i :: v)) +
      proj K L (word b u * TensorAlgebra.ι K ⁅b i, b j⁆ * word b v) := by
    simp only [word_append, word_cons, map_mul]
    change _ = _ + _ * iota K L ⁅b i, b j⁆ * _
    rw [iota_lie]
    change _ = _ + _ * (proj K L (TensorAlgebra.ι K (b i)) * proj K L (TensorAlgebra.ι K (b j)) -
      proj K L (TensorAlgebra.ι K (b j)) * proj K L (TensorAlgebra.ι K (b i))) * _
    noncomm_ring
  rw [e]
  exact S.add_mem (ih _ (below_swap u v hij)) (short _)

/-- Step 1. The ordered words span `U(L)`. -/
lemma spans :
    ⊤ ≤ Submodule.span K (Set.range fun w : Ordered ι => proj K L (word b w)) := by
  intro z _
  obtain ⟨t, rfl⟩ := proj_surjective z
  suffices h : ⊤ ≤ (Submodule.span K (Set.range fun w : Ordered ι =>
    proj K L (word b w))).comap (proj K L).toLinearMap from h (Submodule.mem_top (x := t))
  rw [← (words b).span_eq, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  rw [words_apply]
  exact word_mem b w

omit [LinearOrder ι] in
lemma proj_word (w : List ι) :
    proj K L (word b w) = (w.map fun i => iota K L (b i)).prod := by
  rw [word, map_list_prod, List.map_map]
  rfl

/-- Step 6. The ordered products form a basis. -/
lemma basis : ∃ B : Basis (Ordered ι) K (U K L),
    ∀ w, B w = (w.val.map fun i => iota K L (b i)).prod :=
  ⟨Basis.mk (independent b) (spans b), fun w => by rw [Basis.mk_apply, proj_word]⟩

include b in
/-- Step 6. The words of length one are ordered, so `ι` is injective. -/
lemma injective : Function.Injective (iota K L) := by
  obtain ⟨B, hB⟩ := basis b
  have ind : LinearIndependent K (iota K L ∘ b) := by
    have t := B.linearIndependent.comp (fun i : ι => (⟨[i], List.pairwise_singleton _ _⟩ : Ordered ι))
      fun i j h => by simpa using h
    convert t using 1
    funext i
    simp [hB]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [← b.linearCombination_repr x, Finsupp.apply_linearCombination] at hx
  exact b.repr.map_eq_zero_iff.mp (linearIndependent_iff.mp ind _ hx)

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
/-- ring.lie-representations.pbw.proof. The ordered products are a basis of `U(L)`, the empty
product is `1`, the map `L → U(L)` is injective, and so `L` is a Lie subalgebra of an associative
algebra. -/
theorem pbw (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L] :
    (∀ (ι : Type w) [LinearOrder ι] (b : Basis ι K L),
      ∃ B : Basis {w : List ι // w.Pairwise (· ≤ ·)} K (U K L),
        (∀ w, B w = (w.val.map fun i => iota K L (b i)).prod) ∧ B ⟨[], .nil⟩ = 1) ∧
    Function.Injective (iota K L) ∧
    ∃ (A : Type max u v) (_ : Ring A) (_ : Algebra K A) (S : LieSubalgebra K A),
      Nonempty (L ≃ₗ⁅K⁆ S) := by
  have inj : Function.Injective (iota K L) := by
    let b := Basis.ofVectorSpace K L
    classical
    let _ := linearOrderOfSTO (WellOrderingRel (α := Basis.ofVectorSpaceIndex K L))
    exact injective b
  refine ⟨fun ι _ b => ?_, inj, ?_⟩
  · obtain ⟨B, hB⟩ := basis b
    exact ⟨B, hB, by rw [hB]; rfl⟩
  · let f : L →ₗ⁅K⁆ U K L := { iota K L with map_lie' := fun {x y} => iota_lie x y }
    exact ⟨U K L, inferInstance, inferInstance, f.range, ⟨LieEquiv.ofInjective f inj⟩⟩

end Arche.Lessons.LieRepresentations.Pbw
