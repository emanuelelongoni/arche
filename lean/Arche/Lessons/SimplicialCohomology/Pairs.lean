import Arche.Lessons.SimplicialCohomology.Shared

/-! The complex `D = C_*(K) ⊗ C_*(K)` inside `E ⊗ E`, where `E` is the exterior algebra that
contains the chains, and the sum of all pairs of a front and a back part of a list. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.Pairs
open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared
open scoped TensorProduct

variable {R : Type} [CommRing R] {V : Type}

section operators
variable (R V) in
/-- The boundary without the empty simplex: vertices go to 0. -/
def bt : E R V →ₗ[R] E R V := d R - (ep R).smulRight 1
variable (R V) in
/-- The sign `(-1)^n` on the chains of degree `n`, that is, on the products of `n+1` vertices. -/
def J : E R V →ₗ[R] E R V :=
  -(CliffordAlgebra.involute (Q := (0 : QuadraticForm R (V →₀ R)))).toLinearMap
variable (R) in
/-- Putting `a` in front. -/
def front (a : V) : E R V →ₗ[R] E R V := LinearMap.mulLeft R (vtx R a)

@[simp] lemma front_apply (a : V) (x : E R V) : front R a x = vtx R a * x := rfl
lemma bt_apply (x : E R V) : bt R V x = d R x - ep R x • 1 := rfl
@[simp] lemma bt_vtx (a : V) : bt R V (vtx R a) = 0 := by simp [bt_apply]
@[simp] lemma bt_one : bt R V 1 = 0 := by simp [bt_apply]
lemma bt_join (a : V) (x : E R V) :
    bt R V (vtx R a * x) = x - vtx R a * bt R V x - ep R x • vtx R a - unitPart R x • 1 := by
  rw [bt_apply, bt_apply, d_join, ep_join, mul_sub, mul_smul_comm, mul_one]
  abel
lemma J_join (a : V) (x : E R V) : J R V (vtx R a * x) = -(vtx R a * J R V x) := by
  change -(CliffordAlgebra.involute (vtx R a * x)) = -(vtx R a * -CliffordAlgebra.involute x)
  rw [map_mul, show CliffordAlgebra.involute (vtx R a) = -vtx R a from
    CliffordAlgebra.involute_ι _]
  simp
@[simp] lemma J_one : J R V 1 = -1 := by
  change -(CliffordAlgebra.involute (1 : E R V)) = _
  rw [map_one]
@[simp] lemma J_vtx (a : V) : J R V (vtx R a) = vtx R a := by
  simpa using J_join (R := R) a 1

variable (R V) in
/-- `∂(a ⊗ b) = ∂a ⊗ b + (-1)^{deg a} a ⊗ ∂b`. -/
def dd : E R V ⊗[R] E R V →ₗ[R] E R V ⊗[R] E R V :=
  TensorProduct.map (bt R V) LinearMap.id + TensorProduct.map (J R V) (bt R V)
@[simp] lemma dd_tmul (x y : E R V) :
    dd R V (x ⊗ₜ y) = bt R V x ⊗ₜ y + J R V x ⊗ₜ bt R V y := rfl
end operators

section graded
variable [Finite V] [DecidableEq V] {K : Complex V} {k : ℕ} {x : E R V}

/-- To prove a linear statement for chains, take a word. -/
lemma chain_ind {M : Type*} [AddCommGroup M] [Module R M] (f g : E R V →ₗ[R] M)
    (h : ∀ l : List V, l.length = k → l.toFinset ∈ K.faces → f (word R l) = g (word R l))
    (hx : x ∈ C R K k) : f x = g x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨l, hl, hK, rfl⟩ := hx; exact h l hl hK
  | zero => simp
  | add x y _ _ u v => rw [map_add, map_add, u, v]
  | smul r x _ u => rw [map_smul, map_smul, u]

omit [Finite V] [DecidableEq V] in
lemma J_word (l : List V) : J R V (word R l) = (-1 : R)^(l.length+1) • word R l := by
  induction l with
  | nil => simp [word]
  | cons a l ih => rw [word, J_join, ih, List.length_cons, pow_succ _ (l.length+1)]; simp

lemma J_chain (hx : x ∈ C R K (k+1)) : J R V x = (-1 : R)^k • x :=
  chain_ind (J R V) ((-1 : R)^k • LinearMap.id) (fun l hl _ => by
    rw [J_word, hl]; simp [pow_succ]) hx

lemma ep_chain (hx : x ∈ C R K (k+2)) : ep R x = 0 :=
  chain_ind (ep R) 0 (fun l hl _ => by
    match l, hl with
    | a :: b :: l, _ => rw [word, ep_join, word, unitPart_join]; rfl) hx

lemma unitPart_chain (hx : x ∈ C R K (k+1)) : unitPart R x = 0 :=
  chain_ind (unitPart R) 0 (fun l hl _ => by
    match l, hl with
    | a :: l, _ => rw [word, unitPart_join]; rfl) hx

lemma bt_chain (hx : x ∈ C R K (k+2)) : bt R V x = d R x := by
  rw [bt_apply, ep_chain hx, zero_smul, sub_zero]

lemma bt_zero (hx : x ∈ C R K 1) : bt R V x = 0 :=
  chain_ind (bt R V) 0 (fun l hl _ => by
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
    rw [word_one, bt_vtx]; rfl) hx

lemma bt_mem (hx : x ∈ C R K (k+1)) : bt R V x ∈ C R K k := by
  cases k with
  | zero => rw [bt_zero hx]; exact Submodule.zero_mem _
  | succ k => rw [bt_chain hx]; exact d_mem R hx

lemma bt_bt (hx : x ∈ C R K (k+1)) : bt R V (bt R V x) = 0 := by
  match k, hx with
  | 0, hx => rw [bt_zero hx, map_zero]
  | 1, hx => exact bt_zero (bt_mem hx)
  | k+2, hx => rw [bt_chain (bt_mem hx), bt_chain hx, dd_zero hx]

/-- `J` and the boundary anticommute. -/
lemma J_bt (hx : x ∈ C R K (k+1)) : J R V (bt R V x) = -bt R V (J R V x) := by
  cases k with
  | zero => rw [bt_zero hx, map_zero, J_chain hx, map_smul, bt_zero hx]; simp
  | succ k => rw [J_chain (bt_mem hx), J_chain hx, map_smul, pow_succ]; simp

variable (R K) in
/-- The elements of degree `n` of `C_*(K) ⊗ C_*(K)`. -/
def T (n : ℕ) : Submodule R (E R V ⊗[R] E R V) :=
  Submodule.span R {t | ∃ p q, p + q = n ∧ ∃ x ∈ C R K (p+1), ∃ y ∈ C R K (q+1), x ⊗ₜ y = t}

lemma T_gen {p q n : ℕ} (h : p + q = n) {x y : E R V} (hx : x ∈ C R K (p+1))
    (hy : y ∈ C R K (q+1)) : x ⊗ₜ[R] y ∈ T R K n :=
  Submodule.subset_span ⟨p, q, h, x, hx, y, hy, rfl⟩

/-- To prove a linear statement for pairs, take a product. -/
lemma T_ind {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f g : E R V ⊗[R] E R V →ₗ[R] M)
    (h : ∀ p q, p + q = n → ∀ x ∈ C R K (p+1), ∀ y ∈ C R K (q+1), f (x ⊗ₜ y) = g (x ⊗ₜ y))
    {t : E R V ⊗[R] E R V} (ht : t ∈ T R K n) : f t = g t := by
  induction ht using Submodule.span_induction with
  | mem x hx => obtain ⟨p, q, e, x, hx, y, hy, rfl⟩ := hx; exact h p q e x hx y hy
  | zero => simp
  | add x y _ _ u v => rw [map_add, map_add, u, v]
  | smul r x _ u => rw [map_smul, map_smul, u]

lemma T_map {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M] (Q : Submodule R M)
    (f : E R V ⊗[R] E R V →ₗ[R] M)
    (h : ∀ p q, p + q = n → ∀ x ∈ C R K (p+1), ∀ y ∈ C R K (q+1), f (x ⊗ₜ y) ∈ Q)
    {t : E R V ⊗[R] E R V} (ht : t ∈ T R K n) : f t ∈ Q := by
  refine (Submodule.span_le (p := Q.comap f)).mpr ?_ ht
  rintro _ ⟨p, q, e, x, hx, y, hy, rfl⟩
  exact h p q e x hx y hy

lemma T_mono {K L : Complex V} (h : K.faces ⊆ L.faces) (n : ℕ) : T R K n ≤ T R L n :=
  Submodule.span_mono fun _ ⟨p, q, e, x, hx, y, hy, g⟩ =>
    ⟨p, q, e, x, C_mono h _ hx, y, C_mono h _ hy, g⟩

lemma dd_mem {n : ℕ} {t : E R V ⊗[R] E R V} (ht : t ∈ T R K (n+1)) : dd R V t ∈ T R K n := by
  refine T_map _ _ (fun p q e x hx y hy => ?_) ht
  rw [dd_tmul]
  refine Submodule.add_mem _ ?_ ?_
  · cases p with
    | zero => rw [bt_zero hx, TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    | succ p => exact T_gen (by omega) (bt_mem hx) hy
  · rw [J_chain hx, ← TensorProduct.smul_tmul']
    refine Submodule.smul_mem _ _ ?_
    cases q with
    | zero => rw [bt_zero hy, TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    | succ q => exact T_gen (by omega) hx (bt_mem hy)

lemma dd_dd {n : ℕ} {t : E R V ⊗[R] E R V} (ht : t ∈ T R K n) : dd R V (dd R V t) = 0 := by
  refine T_ind ((dd R V).comp (dd R V)) 0 (fun p q _ x hx y hy => ?_) ht
  change dd R V (dd R V _) = 0
  rw [dd_tmul, map_add, dd_tmul, dd_tmul, bt_bt hx, bt_bt hy, J_bt hx, TensorProduct.neg_tmul]
  simp

variable (R K) in
/-- The complex `D = C_*(K) ⊗ C_*(K)`. -/
def D : Cx.{0} R where
  X n := T R K n
  bd _ := (dd R V).restrict fun _ h => dd_mem h
  sq _ x := Subtype.ext (dd_dd x.property)
end graded

section lists
/-- The alternating sum of the values on the lists with one member left out. -/
def alt {M : Type*} [AddCommGroup M] : (List V → M) → List V → M
  | _, [] => 0
  | F, a :: l => F l - alt (fun u => F (a :: u)) l

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

lemma alt_congr {F G : List V → M} (l : List V) (h : ∀ u, u.Sublist l → u.length + 1 = l.length →
    F u = G u) : alt F l = alt G l := by
  induction l generalizing F G with
  | nil => rfl
  | cons a l ih =>
    rw [alt, alt, h l (List.sublist_cons_self a l) rfl,
      ih fun u hu hl => h _ (hu.cons_cons a) (by simpa using hl)]

lemma alt_map (f : M →ₗ[R] N) (F : List V → M) (l : List V) :
    f (alt F l) = alt (fun u => f (F u)) l := by
  induction l generalizing F with
  | nil => exact map_zero f
  | cons a l ih => rw [alt, alt, map_sub, ih]

lemma alt_sub (F G : List V → M) (l : List V) :
    alt (fun u => F u - G u) l = alt F l - alt G l := by
  induction l generalizing F G with
  | nil => simp [alt]
  | cons a l ih => rw [alt, alt, alt, ih]; abel
lemma alt_add (F G : List V → M) (l : List V) :
    alt (fun u => F u + G u) l = alt F l + alt G l := by
  induction l generalizing F G with
  | nil => simp [alt]
  | cons a l ih => rw [alt, alt, alt, ih]; abel

lemma d_alt (l : List V) : d R (word R l) = alt (word R) l := by
  induction l with
  | nil => simp [word, alt]
  | cons a l ih =>
    rw [word, d_join, ih, alt]
    exact congrArg _ (alt_map (front R a) (word R) l)

variable (R) in
/-- `Δ[v_0,…,v_n]`, the sum of all `[v_0,…,v_p] ⊗ [v_p,…,v_n]`, by recursion. -/
def split : List V → E R V ⊗[R] E R V
  | [] => 0
  | a :: l => vtx R a ⊗ₜ word R (a :: l) + TensorProduct.map (front R a) LinearMap.id (split l)

/-- The sum of the idea of the proof. -/
lemma split_sum (l : List V) : split R l =
    ∑ p ∈ Finset.range l.length, word R (l.take (p+1)) ⊗ₜ[R] word R (l.drop p) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', split, ih, map_sum, add_comm]
    congr 1
    simp [word]

/-- The part with a front of one vertex. -/
lemma ep_split (a : V) (l : List V) :
    TensorProduct.map ((ep R).smulRight (vtx R a)) LinearMap.id (split R l) =
      vtx R a ⊗ₜ word R l - unitPart R (word R l) • (vtx R a ⊗ₜ 1) := by
  have none : ∀ (b : V) (l : List V),
      TensorProduct.map ((ep R).smulRight (vtx R a)) LinearMap.id
        (TensorProduct.map (front R b) LinearMap.id (split R l)) = 0 := by
    intro b l
    rw [split_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    cases l with
    | nil => simp at hp
    | cons c l => simp [word, ep_join]
  cases l with
  | nil => simp [split, word]
  | cons b l => rw [split, map_add, none]; simp [word]

lemma unit_split (l : List V) :
    TensorProduct.map ((unitPart R).smulRight (1 : E R V)) LinearMap.id (split R l) = 0 := by
  rw [split_sum, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  cases l with
  | nil => simp at hp
  | cons c l => simp [word]

/-- The boundary of the pairs with one more vertex in front. -/
lemma dd_front (a : V) (t : E R V ⊗[R] E R V) :
    dd R V (TensorProduct.map (front R a) LinearMap.id t) =
      t - TensorProduct.map (front R a) LinearMap.id (dd R V t)
        - TensorProduct.map ((ep R).smulRight (vtx R a)) LinearMap.id t
        - TensorProduct.map ((unitPart R).smulRight (1 : E R V)) LinearMap.id t := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul x y =>
    simp only [TensorProduct.map_tmul, dd_tmul, front_apply, LinearMap.id_apply, bt_join, J_join,
      LinearMap.smulRight_apply, map_add, TensorProduct.sub_tmul, TensorProduct.neg_tmul]
    abel

/-- Steps 1 and 2. The boundary of the sum of all pairs is the alternating sum over the faces.
In `∂([a] ⊗ [a,l])` the member that leaves out `a` cancels the member of `∂([a,b] ⊗ [b,…])` that
leaves out `b`. -/
theorem dd_split (l : List V) : dd R V (split R l) = alt (split R) l := by
  induction l with
  | nil => simp [split, alt]
  | cons a l ih =>
    rw [split, map_add, dd_front, ih, ep_split, unit_split, alt, dd_tmul, bt_vtx, J_vtx]
    have e : alt (fun u => split R (a :: u)) l =
        vtx R a ⊗ₜ (vtx R a * d R (word R l)) +
          TensorProduct.map (front R a) LinearMap.id (alt (split R) l) := by
      change alt (fun u => vtx R a ⊗ₜ word R (a :: u) + _) l = _
      rw [alt_add, alt_map, d_alt]
      congr 1
      exact (alt_map ((TensorProduct.mk R _ _ (vtx R a)).comp (front R a)) (word R) l).symm
    rw [e, word, bt_apply, d_join, ep_join]
    simp only [TensorProduct.zero_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_smul]
    abel
end lists
end Arche.Lessons.SimplicialCohomology.Pairs
