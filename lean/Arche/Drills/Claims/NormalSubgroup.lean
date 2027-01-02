import Mathlib

/-! Certificates for the claims on the page of `grp.cosets.normal-subgroup`. The group of the square
is `DihedralGroup 4`: `r i` are the four turns and `sr i` the four flips. `onCorners` says which move
of the square each element is. -/

set_option autoImplicit false

open Equiv

namespace Arche.Drills.Claims.NormalSubgroup

/-- The group of the square. -/
abbrev Sq := DihedralGroup 4

open DihedralGroup

/-- A corner is a pair (is it on the right?, is it far?). This is the quarter turn of the corners,
against the clock: right near, right far, left far, left near. -/
def quarter : Perm (Bool × Bool) where
  toFun p := (!p.2, p.1)
  invFun p := (p.2, !p.1)
  left_inv := by decide
  right_inv := by decide

/-- The exchange of left and right on the corners. -/
def leftRight : Perm (Bool × Bool) where
  toFun p := (!p.1, p.2)
  invFun p := (!p.1, p.2)
  left_inv := by decide
  right_inv := by decide

/-- What an element of the group of the square does to the four corners. -/
def onCorners : Sq →* Perm (Bool × Bool) where
  toFun
    | r i => quarter ^ i.val
    | sr i => leftRight * quarter ^ i.val
  map_one' := by decide
  map_mul' := by decide

/-- `Sq` is the group of the square: its elements are, each once, the permutations of the corners
that keep opposite corners opposite. The element `r 1` is a quarter turn, `r 2` the half turn, `sr 0`
exchanges left and right, `sr 2` near and far, and `sr 1` and `sr 3` are the flips about the
diagonals, since each leaves two opposite corners in their places. -/
theorem square :
    Function.Injective onCorners ∧
    (∀ σ : Perm (Bool × Bool), (∃ g, onCorners g = σ) ↔
      ∀ p : Bool × Bool, σ (!p.1, !p.2) = (!(σ p).1, !(σ p).2)) ∧
    (∀ p, onCorners (r 1) p = (!p.2, p.1)) ∧ (∀ p, onCorners (r 2) p = (!p.1, !p.2)) ∧
    (∀ p, onCorners (sr 0) p = (!p.1, p.2)) ∧ (∀ p, onCorners (sr 2) p = (p.1, !p.2)) ∧
    (∀ p, onCorners (sr 1) p = (p.2, p.1)) ∧ (∀ p, onCorners (sr 3) p = (!p.2, !p.1)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `grp.cosets.normal-subgroup#chairs`: conjugation by either quarter turn carries the exchange of
left and right to the exchange of near and far, which is another move. The half turn is carried to
itself by all eight, the set of the four turns too, and each flip carries each quarter turn to its
inverse, which is the other quarter turn. -/
theorem chairs :
    (∀ g : Sq, g = r 1 ∨ g = r 3 → g * sr 0 * g⁻¹ = sr 2) ∧ (sr 2 : Sq) ≠ sr 0 ∧
    (∀ g : Sq, g * r 2 * g⁻¹ = r 2) ∧
    (∀ g : Sq, (fun h => g * h * g⁻¹) '' Set.range r = Set.range r) ∧
    (∀ (i : ZMod 4) (q : Sq), q = r 1 ∨ q = r 3 →
      sr i * q * (sr i)⁻¹ = q⁻¹ ∧ q⁻¹ ≠ q ∧ (q⁻¹ = r 1 ∨ q⁻¹ = r 3)) := by
  refine ⟨by decide, by decide, by decide, fun g => ?_, by decide⟩
  have h : ∀ (g : Sq) (i : ZMod 4), ∃ j : ZMod 4, g * r i * g⁻¹ = r j := by decide
  have h' : ∀ (g : Sq) (i : ZMod 4), ∃ j : ZMod 4, g * r j * g⁻¹ = r i := by decide
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := h g i
    exact ⟨j, hj.symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := h' g i
    exact ⟨r j, ⟨j, rfl⟩, hj⟩

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- An isometry of the plane carries a sum `x + v` to `f x` plus a vector that depends on `v` only. -/
theorem isometry_add (f : Plane ≃ᵢ Plane) (v : Plane) : ∃ w, ∀ x, f (x + v) = f x + w := by
  refine ⟨f.toRealAffineIsometryEquiv.linearIsometryEquiv v, fun x => ?_⟩
  have := f.toRealAffineIsometryEquiv.map_vadd x v
  simpa [add_comm] using this

/-- `grp.cosets.normal-subgroup#table-normal`: each of the sets named in the first table is a
subgroup, and it is normal. -/
theorem table_normal :
    (∃ N : Subgroup Sq, (∀ x, x ∈ N ↔ ∃ i, x = r i) ∧ N.Normal) ∧
    (∃ N : Subgroup (Plane ≃ᵢ Plane), (∀ f, f ∈ N ↔ ∃ v, ∀ x, f x = x + v) ∧ N.Normal) ∧
    (∀ n : ℕ, ∃ N : Subgroup (GL (Fin n) ℝ),
      (∀ A, A ∈ N ↔ (A : Matrix (Fin n) (Fin n) ℝ).det = 1) ∧ N.Normal) ∧
    (∀ n : ℕ, ∃ N : Subgroup (Perm (Fin n)), (∀ σ, σ ∈ N ↔ Perm.sign σ = 1) ∧ N.Normal) ∧
    (∀ (A : Type*) [CommGroup A] (H : Subgroup A), H.Normal) := by
  refine ⟨⟨⟨⟨⟨{x | ∃ i, x = r i}, ?_⟩, ⟨0, rfl⟩⟩, ?_⟩, fun _ => Iff.rfl, ⟨?_⟩⟩,
    ⟨⟨⟨⟨{f | ∃ v, ∀ x, f x = x + v}, ?_⟩, ⟨0, fun x => by simp⟩⟩, ?_⟩, fun _ => Iff.rfl, ⟨?_⟩⟩,
    fun n => ⟨Matrix.GeneralLinearGroup.det.ker, fun A => ?_, inferInstance⟩,
    fun n => ⟨alternatingGroup (Fin n), fun σ => Perm.mem_alternatingGroup, inferInstance⟩,
    fun A _ H => inferInstance⟩
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨-i, rfl⟩
  · rintro _ ⟨i, rfl⟩ g
    exact (by decide : ∀ (g : Sq) (i : ZMod 4), ∃ j : ZMod 4, g * r i * g⁻¹ = r j) g i
  · rintro f g ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨w + v, fun x => by rw [IsometryEquiv.mul_apply, hw, hv, add_assoc]⟩
  · rintro f ⟨v, hv⟩
    refine ⟨-v, fun x => f.injective ?_⟩
    rw [IsometryEquiv.apply_inv_self, hv]; simp
  · rintro f ⟨v, hv⟩ g
    obtain ⟨w, hw⟩ := isometry_add g v
    refine ⟨w, fun x => ?_⟩
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hv, hw, IsometryEquiv.apply_inv_self]
  · rw [MonoidHom.mem_ker, ← Units.val_inj]; rfl

/-- The map `f` is the turn of the plane about `p` by the angle `θ`. -/
def IsTurn (p : Plane) (θ : ℝ) (f : Plane → Plane) : Prop :=
  ∀ x, f x 0 = p 0 + (Real.cos θ * (x 0 - p 0) - Real.sin θ * (x 1 - p 1)) ∧
    f x 1 = p 1 + (Real.sin θ * (x 0 - p 0) + Real.cos θ * (x 1 - p 1))

/-- `grp.cosets.normal-subgroup#table-not-normal`: each of the sets named in the last column of the
first table is a subgroup, and it is not normal. -/
theorem table_not_normal :
    (∃ H : Subgroup Sq, (∀ x, x ∈ H ↔ x = 1 ∨ x = sr 0) ∧ ¬ H.Normal) ∧
    (∀ p : Plane, ∃ H : Subgroup (Plane ≃ᵢ Plane),
      (∀ f, f ∈ H ↔ ∃ θ, IsTurn p θ f) ∧ ¬ H.Normal) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ H : Subgroup (GL (Fin n) ℝ),
      (∀ A, A ∈ H ↔ (A : Matrix (Fin n) (Fin n) ℝ).IsDiag) ∧ ¬ H.Normal) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ a : Fin n, ∃ H : Subgroup (Perm (Fin n)),
      (∀ σ, σ ∈ H ↔ σ a = a) ∧ ¬ H.Normal) := by
  refine ⟨⟨⟨⟨⟨{x | x = 1 ∨ x = sr 0}, ?_⟩, Or.inl rfl⟩, ?_⟩, fun _ => Iff.rfl, fun h => ?_⟩,
    fun p => ⟨⟨⟨⟨{f | ∃ θ, IsTurn p θ f}, ?_⟩, ⟨0, fun x => by simp⟩⟩, ?_⟩,
      fun _ => Iff.rfl, fun h => ?_⟩,
    fun n hn => ⟨⟨⟨⟨{A | (A : Matrix (Fin n) (Fin n) ℝ).IsDiag}, ?_⟩, ?_⟩, ?_⟩,
      fun _ => Iff.rfl, fun h => ?_⟩,
    fun n hn a => ⟨MulAction.stabilizer (Perm (Fin n)) a, fun _ => Iff.rfl, fun h => ?_⟩⟩
  · exact fun {a b} => (by decide : ∀ a b : Sq, a = 1 ∨ a = sr 0 → b = 1 ∨ b = sr 0 →
      a * b = 1 ∨ a * b = sr 0) a b
  · exact fun {a} => (by decide : ∀ a : Sq, a = 1 ∨ a = sr 0 → a⁻¹ = 1 ∨ a⁻¹ = sr 0) a
  · exact (by decide : ¬ (r 1 * sr 0 * (r 1)⁻¹ = (1 : Sq) ∨ r 1 * sr 0 * (r 1)⁻¹ = (sr 0 : Sq)))
      (h.conj_mem (sr 0) (Or.inr rfl) (r 1))
  · rintro f g ⟨θ, hf⟩ ⟨φ, hg⟩
    refine ⟨θ + φ, fun x => ?_⟩
    rw [IsometryEquiv.mul_apply, (hf _).1, (hf _).2, (hg _).1, (hg _).2, Real.cos_add, Real.sin_add]
    constructor <;> ring
  · rintro f ⟨θ, hf⟩
    refine ⟨-θ, fun x => ?_⟩
    have h := hf (f⁻¹ x)
    rw [IsometryEquiv.apply_inv_self] at h
    rw [h.1, h.2, Real.cos_neg, Real.sin_neg]
    have := Real.sin_sq_add_cos_sq θ
    constructor
    · linear_combination (p 0 - f⁻¹ x 0) * this
    · linear_combination (p 1 - f⁻¹ x 1) * this
  · let v : Plane := EuclideanSpace.single 0 1
    let u : Plane ≃ᵢ Plane := (AffineIsometryEquiv.pointReflection ℝ p).toIsometryEquiv
    have hu : ∀ x, u x = p - x + p := fun x => by
      simp [u, AffineIsometryEquiv.pointReflection_apply]
    obtain ⟨θ, hθ⟩ := h.conj_mem u ⟨Real.pi, fun x => by
      rw [hu]; simp; constructor <;> ring⟩ (IsometryEquiv.addRight v)
    have h0 := (hθ p).1
    have e : ((IsometryEquiv.addRight v)⁻¹ : Plane ≃ᵢ Plane) p = p - v := by
      apply (IsometryEquiv.addRight v).injective
      rw [IsometryEquiv.apply_inv_self]; simp
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, e, hu] at h0
    simp [v] at h0
    linarith
  · intro A B hA hB
    have ha := ((Matrix.isDiag_iff_diagonal_diag _).mp hA).symm
    have hb := ((Matrix.isDiag_iff_diagonal_diag _).mp hB).symm
    change ((A * B : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).IsDiag
    rw [Units.val_mul, ha, hb, Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _
  · exact Matrix.isDiag_one
  · intro A hA
    change ((A⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).IsDiag
    rw [Matrix.coe_units_inv, ← (Matrix.isDiag_iff_diagonal_diag _).mp hA, Matrix.inv_diagonal]
    exact Matrix.isDiag_diagonal _
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    let g : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection i j 1)
      (by rw [Matrix.det_transvection_of_ne _ _ hij]; exact one_ne_zero)
    let d : Fin n → ℝ := fun k => if k = i then 2 else 1
    let D : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal d) (by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => by simp only [d]; split_ifs <;> norm_num)
    have hc : ((g * D * g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).IsDiag :=
      h.conj_mem D (Matrix.isDiag_diagonal d) g
    have hc' := (Matrix.isDiag_iff_diagonal_diag _).mp hc
    set c := Matrix.diag ((g * D * g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
    have e : Matrix.diagonal c * Matrix.transvection i j 1
        = Matrix.transvection i j 1 * Matrix.diagonal d := by
      rw [hc']
      exact congrArg Units.val (inv_mul_cancel_right (g * D) g)
    have e1 := congrFun (congrFun e i) i
    have e2 := congrFun (congrFun e i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at e1 e2
    simp [Matrix.transvection, d, hij, hij.symm] at e1 e2
    rw [e1] at e2
    norm_num at e2
  · obtain ⟨b, hb⟩ : ∃ b : Fin n, b ≠ a := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      exact exists_ne a
    obtain ⟨c, hc⟩ : ∃ c : Fin n, c ∉ ({a, b} : Finset (Fin n)) := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card (fun x _ => hcon x : Finset.univ ⊆ ({a, b} : Finset (Fin n)))
      have h2 : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have h1 : swap a b * swap b c * (swap a b)⁻¹ ∈ MulAction.stabilizer (Perm (Fin n)) a :=
      h.conj_mem _ (swap_apply_of_ne_of_ne hb.symm (Ne.symm hc.1)) _
    have h2 : (swap a b * swap b c * (swap a b)⁻¹) a = a := h1
    simp [swap_apply_of_ne_of_ne hc.1 hc.2] at h2
    exact hc.1 h2

/-- `grp.cosets.normal-subgroup#collect`: if `N` is normal, a product `a₁n₁a₂n₂⋯aₖnₖ` is
`a₁a₂⋯aₖ` times an element of `N`. -/
theorem collect {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (k : ℕ) (a n : Fin k → G)
    (hn : ∀ i, n i ∈ N) :
    ∃ m ∈ N, (List.ofFn fun i => a i * n i).prod = (List.ofFn a).prod * m := by
  induction k with
  | zero => exact ⟨1, N.one_mem, by simp⟩
  | succ k ih =>
    obtain ⟨m, hm, e⟩ := ih (fun i => a i.succ) (fun i => n i.succ) fun i => hn _
    refine ⟨((List.ofFn fun i => a i.succ).prod)⁻¹ * n 0 * (List.ofFn fun i => a i.succ).prod * m,
      N.mul_mem ?_ hm, ?_⟩
    · simpa using (inferInstance : N.Normal).conj_mem (n 0) (hn 0)
        ((List.ofFn fun i => a i.succ).prod)⁻¹
    · rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, e]
      group

/-- Is this move of the square a flip? -/
def isFlip : Sq → Bool
  | r _ => false
  | sr _ => true

/-- `grp.cosets.normal-subgroup#parity-of-flips`: let `s` be a flip. Every flip is `s` times a turn,
and a product of moves of which `k` are flips is `s ^ k` times a turn. If `k` is even it is a
turn. -/
theorem parity_of_flips (s : Sq) (hs : isFlip s) :
    (∀ x : Sq, isFlip x → ∃ i, x = s * r i) ∧
    (∀ l : List Sq, ∃ i, l.prod = s ^ l.countP isFlip * r i) ∧
    (∀ l : List Sq, Even (l.countP isFlip) → ∃ i, l.prod = r i) := by
  have h1 : ∀ s : Sq, isFlip s → ∀ x : Sq, isFlip x → ∃ i, x = s * r i := by decide
  have h2 : ∀ s : Sq, isFlip s → s * s = 1 := by decide
  have h3 : ∀ s : Sq, isFlip s → ∀ j, ∃ i, r j * s = s * r i := by decide
  have h4 : ∀ x : Sq, isFlip x = false → ∃ i, x = r i := by decide
  have move : ∀ (k : ℕ) (j : ZMod 4), ∃ i, r j * s ^ k = s ^ k * r i := by
    intro k
    induction k with
    | zero => exact fun j => ⟨j, by simp⟩
    | succ k ih =>
      intro j
      obtain ⟨i, hi⟩ := ih j
      obtain ⟨m, hm⟩ := h3 s hs i
      exact ⟨m, by rw [pow_succ, ← mul_assoc, hi, mul_assoc, hm, mul_assoc]⟩
  have main : ∀ l : List Sq, ∃ i, l.prod = s ^ l.countP isFlip * r i := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨i, hi⟩ := ih
      by_cases hx : isFlip x = true
      · obtain ⟨j, hj⟩ := h1 s hs x hx
        obtain ⟨m, hm⟩ := move (l.countP isFlip) j
        refine ⟨m + i, ?_⟩
        rw [List.prod_cons, List.countP_cons_of_pos hx, hi, hj, pow_succ', mul_assoc s,
          ← mul_assoc (r j), hm, mul_assoc, mul_assoc, r_mul_r]
      · obtain ⟨j, hj⟩ := h4 x (by simpa using hx)
        obtain ⟨m, hm⟩ := move (l.countP isFlip) j
        refine ⟨m + i, ?_⟩
        rw [List.prod_cons, List.countP_cons_of_neg hx, hi, hj, ← mul_assoc, hm, mul_assoc, r_mul_r]
  refine ⟨h1 s hs, main, fun l ⟨m, hm⟩ => ?_⟩
  obtain ⟨i, hi⟩ := main l
  refine ⟨i, ?_⟩
  rw [hi, hm, ← mul_pow_mul_self s m (h2 s hs), one_mul]
where
  mul_pow_mul_self (s : Sq) (m : ℕ) (h : s * s = 1) : (1 : Sq) = s ^ (m + m) := by
    rw [← two_mul, pow_mul, pow_two, h, one_pow]

/-- `grp.cosets.normal-subgroup#how-to-see`: the rows of the second table, for every group. "Only one
of its order" says that no other subgroup has as many elements, in the sense of a bijection, so it
speaks of infinite subgroups too; the same for the set of left cosets. -/
theorem how_to_see {G : Type*} [Group G] (H : Subgroup G) :
    (∀ (K : Type*) [Group K] (f : G →* K), (∀ x, x ∈ H ↔ f x = 1) → H.Normal) ∧
    ((∀ K : Subgroup G, Nonempty (K ≃ H) → K = H) → H.Normal) ∧
    ((∀ K : Subgroup G, Nonempty (G ⧸ K ≃ G ⧸ H) → K = H) → H.Normal) ∧
    (H.index = 2 → H.Normal) ∧
    (∀ S T : Set G, Subgroup.closure S = H → Subgroup.closure T = ⊤ →
      (∀ s ∈ S, ∀ t ∈ T, t * s * t⁻¹ ∈ H ∧ t⁻¹ * s * t ∈ H) → H.Normal) ∧
    (H.Normal ↔ ∀ c : ConjClasses G, c.carrier ⊆ H ∨ Disjoint c.carrier (H : Set G)) := by
  refine ⟨fun K _ f hf => ?_, fun h => ?_, fun h => ?_, Subgroup.normal_of_index_eq_two,
    fun S T hS hT h => ?_, fun h c => ?_, fun h => ⟨fun x hx g => ?_⟩⟩
  · rw [show H = f.ker from Subgroup.ext hf]; infer_instance
  · exact Subgroup.normal_iff_map_conj_eq.mpr fun g => h _
      ⟨(H.equivMapOfInjective _ (MulAut.conj g).injective).symm.toEquiv⟩
  · refine Subgroup.normal_iff_map_conj_eq.mpr fun g => h _ ⟨Equiv.symm ?_⟩
    refine Quotient.congr (MulAut.conj g).toEquiv fun a b => ?_
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change a⁻¹ * b ∈ H ↔ (MulAut.conj g a)⁻¹ * MulAut.conj g b ∈ H.map (MulAut.conj g).toMonoidHom
    rw [← map_inv, ← map_mul]
    exact (Subgroup.mem_map_iff_mem (MulAut.conj g).injective).symm
  · have key : ∀ t : G, (∀ s ∈ S, t * s * t⁻¹ ∈ H) → ∀ x ∈ H, t * x * t⁻¹ ∈ H := by
      intro t ht x hx
      have : H ≤ H.comap (MulAut.conj t).toMonoidHom := by
        conv_lhs => rw [← hS]
        exact (Subgroup.closure_le _).mpr ht
      exact this hx
    refine ⟨fun x hx g => ?_⟩
    have hg : g ∈ Subgroup.closure T := hT ▸ Subgroup.mem_top g
    have both : ∀ x ∈ H, g * x * g⁻¹ ∈ H ∧ g⁻¹ * x * g ∈ H := by
      induction hg using Subgroup.closure_induction with
      | mem t ht =>
        refine fun x hx => ⟨key t (fun s hs => (h s hs t ht).1) x hx, ?_⟩
        simpa using key t⁻¹ (fun s hs => by simpa using (h s hs t ht).2) x hx
      | one => intro x hx; simpa using hx
      | mul a b _ _ ha hb =>
        intro x hx
        constructor
        · simpa [mul_assoc] using (ha _ (hb x hx).1).1
        · simpa [mul_assoc] using (hb _ (ha x hx).2).2
      | inv a _ ha => intro x hx; simpa using (ha x hx).symm
    exact (both x hx).1
  · by_cases hc : ∃ x ∈ c.carrier, x ∈ H
    · obtain ⟨x, hxc, hx⟩ := hc
      refine Or.inl fun y hy => ?_
      rw [ConjClasses.mem_carrier_iff_mk_eq] at hxc hy
      obtain ⟨g, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hxc.trans hy.symm))
      exact h.conj_mem x hx g
    · exact Or.inr (Set.disjoint_left.mpr fun x hx hH => hc ⟨x, hx, hH⟩)
  · have hg : g * x * g⁻¹ ∈ (ConjClasses.mk x).carrier :=
      ConjClasses.mem_carrier_iff_mk_eq.mpr
        (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩).symm)
    rcases h (ConjClasses.mk x) with h | h
    · exact h hg
    · exact (Set.disjoint_left.mp h (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl) hx).elim

/-- `grp.cosets.normal-subgroup#forgotten-together`: a homomorphism that sends `h` to `e` sends every
conjugate of `h` to `e`, so the elements sent to `e` form a normal subgroup; and every normal
subgroup arises in this way. -/
theorem forgotten_together.{u, v} {G : Type u} [Group G] :
    (∀ (K : Type v) [Group K] (f : G →* K) (h : G), f h = 1 → ∀ g, f (g * h * g⁻¹) = 1) ∧
    (∀ (K : Type v) [Group K] (f : G →* K), f.ker.Normal) ∧
    (∀ H : Subgroup G, (∃ (K : Type u) (_ : Group K) (f : G →* K), f.ker = H) ↔ H.Normal) := by
  refine ⟨fun K _ f h hh g => by simp [hh], fun K _ f => inferInstance, fun H => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨K, _, f, rfl⟩
    infer_instance
  · exact ⟨G ⧸ H, inferInstance, QuotientGroup.mk' H, QuotientGroup.ker_mk' H⟩

/-- A permutation undoes its inverse. -/
theorem perm_apply_inv {α : Type*} (f : Perm α) (x : α) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

/-- The group of the maps `q ↦ αq + β` of `ℚ` with `α ≠ 0`. -/
def Aff : Subgroup (Perm ℚ) where
  carrier := {f | ∃ α β : ℚ, α ≠ 0 ∧ ∀ q, f q = α * q + β}
  mul_mem' := by
    rintro f g ⟨a, b, ha, hf⟩ ⟨c, d, hc, hg⟩
    exact ⟨a * c, a * d + b, mul_ne_zero ha hc, fun q => by rw [Perm.mul_apply, hg, hf]; ring⟩
  one_mem' := ⟨1, 0, one_ne_zero, fun q => by simp⟩
  inv_mem' := by
    rintro f ⟨a, b, ha, hf⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun q => f.injective ?_⟩
    rw [perm_apply_inv, hf]
    field_simp
    ring

/-- The translations by integers, in the group of the maps `q ↦ αq + β`. -/
def intShifts : Subgroup Aff where
  carrier := {f | ∃ m : ℤ, ∀ q, f.1 q = q + m}
  mul_mem' := by
    rintro f g ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨n + m, fun q => by
      rw [Subgroup.coe_mul, Perm.mul_apply, hn, hm]; push_cast; ring⟩
  one_mem' := ⟨0, fun q => by simp⟩
  inv_mem' := by
    rintro f ⟨m, hm⟩
    refine ⟨-m, fun q => f.1.injective ?_⟩
    rw [Subgroup.coe_inv, perm_apply_inv, hm]
    push_cast; ring

/-- `grp.cosets.normal-subgroup#words`: what one gets when the words of the definition are changed. -/
theorem words :
    (∀ (G : Type*) [Group G] (H : Subgroup G), ∀ g ∈ H, ∀ h ∈ H, g * h * g⁻¹ ∈ H) ∧
    (∃ g : Aff, (∀ q, g.1 q = 2 * q) ∧
      (fun h => g * h * g⁻¹) '' (intShifts : Set Aff) = {f : Aff | ∃ m : ℤ, ∀ q : ℚ, f.1 q = q + 2 * m} ∧
      (fun h => g * h * g⁻¹) '' (intShifts : Set Aff) ⊂ intShifts ∧
      ¬ (fun h => g⁻¹ * h * g) '' (intShifts : Set Aff) ⊆ intShifts) ∧
    (∃ (i : ZMod 4) (g : Sq), g * r i ≠ r i * g) ∧
    (∃ A : Finset (Perm (Fin 3)), A = {1, swap 0 1, swap 0 2, swap 1 2} ∧
      (∀ σ : Perm (Fin 3), σ ∈ A ↔ σ = 1 ∨ σ.IsSwap) ∧
      (∀ g, ∀ h ∈ A, g * h * g⁻¹ ∈ A) ∧
      ∀ s t : Perm (Fin 3), s.IsSwap → t.IsSwap → s ≠ t → s * t ∉ A) := by
  refine ⟨fun G _ H g hg h hh => H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg), ?_, by decide,
    _, rfl, ?_, by decide, ?_⟩
  · let g : Aff := ⟨Equiv.mulLeft₀ 2 two_ne_zero, 2, 0, two_ne_zero, fun q => by simp⟩
    have hg : ∀ q, g.1 q = 2 * q := fun q => rfl
    have hg' : ∀ q, (g⁻¹).1 q = q / 2 := fun q => by
      apply g.1.injective
      rw [Subgroup.coe_inv, perm_apply_inv, hg]; ring
    let S : ℚ → Aff := fun b =>
      ⟨Equiv.addRight b, 1, b, one_ne_zero, fun q => by simp⟩
    have hS : ∀ b q, (S b).1 q = q + b := fun b q => rfl
    have img : (fun h => g * h * g⁻¹) '' (intShifts : Set Aff)
        = {f : Aff | ∃ m : ℤ, ∀ q : ℚ, f.1 q = q + 2 * m} := by
      ext f
      constructor
      · rintro ⟨h, ⟨m, hm⟩, rfl⟩
        refine ⟨m, fun q => ?_⟩
        change g.1 (h.1 ((g⁻¹).1 q)) = _
        rw [hg', hm, hg]; ring
      · rintro ⟨m, hm⟩
        refine ⟨S m, ⟨m, hS m⟩, Subtype.ext (Equiv.ext fun q => ?_)⟩
        change g.1 ((S m).1 ((g⁻¹).1 q)) = _
        rw [hg', hS, hg, hm]; ring
    refine ⟨g, hg, img, ?_, fun hsub => ?_⟩
    · rw [img, Set.ssubset_iff_of_subset]
      · refine ⟨S 1, ⟨1, fun q => by simp [hS]⟩, ?_⟩
        rintro ⟨m, hm⟩
        have := hm 0
        rw [hS] at this
        have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * m)
        omega
      · rintro f ⟨m, hm⟩
        exact ⟨2 * m, fun q => by rw [hm]; push_cast; ring⟩
    · obtain ⟨m, hm⟩ := hsub ⟨S 1, ⟨1, fun q => by simp [hS]⟩, rfl⟩
      have h0 : (g⁻¹).1 ((S 1).1 (g.1 0)) = 0 + m := hm 0
      rw [hg, hS, hg'] at h0
      have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * m)
      omega
  · unfold Perm.IsSwap; decide
  · unfold Perm.IsSwap; decide

/-- `grp.cosets.normal-subgroup#relative`: with `s` the exchange of left and right and `t` that of
near and far, `st` is the half turn, `V = {e, s, t, st}` is an abelian normal subgroup of the group of
the square, and `K = {e, s}` is normal in `V` but not in the whole group. -/
theorem relative :
    ∃ s t : Sq, s = sr 0 ∧ t = sr 2 ∧ s * t = r 2 ∧
    ∃ V K : Subgroup Sq, (V : Set Sq) = {1, s, t, s * t} ∧ (K : Set Sq) = {1, s} ∧
      (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) ∧ V.Normal ∧
      K ≤ V ∧ (K.subgroupOf V).Normal ∧ ¬ K.Normal := by
  let V : Subgroup Sq :=
    { carrier := {x | x = 1 ∨ x = sr 0 ∨ x = sr 2 ∨ x = sr 0 * sr 2}
      mul_mem' := fun {a b} => (by decide : ∀ a b : Sq,
        (a = 1 ∨ a = sr 0 ∨ a = sr 2 ∨ a = sr 0 * sr 2) →
        (b = 1 ∨ b = sr 0 ∨ b = sr 2 ∨ b = sr 0 * sr 2) →
        (a * b = 1 ∨ a * b = sr 0 ∨ a * b = sr 2 ∨ a * b = sr 0 * sr 2)) a b
      one_mem' := Or.inl rfl
      inv_mem' := fun {a} => (by decide : ∀ a : Sq,
        (a = 1 ∨ a = sr 0 ∨ a = sr 2 ∨ a = sr 0 * sr 2) →
        (a⁻¹ = 1 ∨ a⁻¹ = sr 0 ∨ a⁻¹ = sr 2 ∨ a⁻¹ = sr 0 * sr 2)) a }
  obtain ⟨⟨K, hK, hKn⟩, -⟩ := table_not_normal
  have hV : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x := fun x hx y hy => (by decide : ∀ a b : Sq,
        (a = 1 ∨ a = sr 0 ∨ a = sr 2 ∨ a = sr 0 * sr 2) →
        (b = 1 ∨ b = sr 0 ∨ b = sr 2 ∨ b = sr 0 * sr 2) → a * b = b * a) x y hx hy
  refine ⟨sr 0, sr 2, rfl, rfl, by decide, V, K, rfl, Set.ext hK, hV, ⟨fun x hx g => ?_⟩,
    fun x hx => ?_, ⟨fun x hx g => ?_⟩, hKn⟩
  · exact (by decide : ∀ a g : Sq, (a = 1 ∨ a = sr 0 ∨ a = sr 2 ∨ a = sr 0 * sr 2) →
      (g * a * g⁻¹ = 1 ∨ g * a * g⁻¹ = sr 0 ∨ g * a * g⁻¹ = sr 2 ∨ g * a * g⁻¹ = sr 0 * sr 2)) x g hx
  · rcases (hK x).mp hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have : g * x * g⁻¹ = x := by
      have c : g * x = x * g := Subtype.ext (hV g g.2 x x.2)
      rw [c, mul_inv_cancel_right]
    rwa [this]

/-- The six normal subgroups of the group of the square, as sets: `{e}`, `{e, r²}`, the turns, `{e, r²}`
with the flips about the lines through midpoints of sides, `{e, r²}` with the flips about the
diagonals, and everything. -/
def six : Finset (Finset Sq) :=
  {{1}, {1, r 2}, {1, r 1, r 2, r 3}, {1, r 2, sr 0, sr 2}, {1, r 2, sr 1, sr 3}, Finset.univ}

/-- The four other subgroups, as sets: `{e, x}` for the four flips `x`. -/
def four : Finset (Finset Sq) := {{1, sr 0}, {1, sr 1}, {1, sr 2}, {1, sr 3}}

/-- `grp.cosets.normal-subgroup#tile`: the normal subgroups of the group of the square are the six in
`six`, the other subgroups are the four in `four`. Each set in the two lists is a subgroup, and the
lists have six and four different members. -/
theorem tile :
    (∀ H : Subgroup Sq, H.Normal ↔ ∃ s ∈ six, (H : Set Sq) = s) ∧
    (∀ H : Subgroup Sq, ¬ H.Normal ↔ ∃ s ∈ four, (H : Set Sq) = s) ∧
    (∀ s ∈ six ∪ four, ∃ H : Subgroup Sq, (H : Set Sq) = s) ∧
    six.card = 6 ∧ four.card = 4 := by
  classical
  have all : ∀ s : Finset Sq, 1 ∈ s → (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) → s ∈ six ∨ s ∈ four := by
    decide +kernel
  have h6 : ∀ s ∈ six, ∀ a ∈ s, ∀ g : Sq, g * a * g⁻¹ ∈ s := by decide +kernel
  have h4 : ∀ s ∈ four, ¬ ∀ a ∈ s, ∀ g : Sq, g * a * g⁻¹ ∈ s := by decide +kernel
  have sub : ∀ s ∈ six ∪ four, 1 ∈ s ∧ (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ ∀ a ∈ s, a⁻¹ ∈ s := by
    decide +kernel
  have n6 : ∀ H : Subgroup Sq, (∃ s ∈ six, (H : Set Sq) = s) → H.Normal := by
    rintro H ⟨s, hs, e⟩
    have m : ∀ x, x ∈ H ↔ x ∈ s := fun x => by rw [← SetLike.mem_coe, e, Finset.mem_coe]
    exact ⟨fun x hx g => (m _).mpr (h6 s hs x ((m x).mp hx) g)⟩
  have n4 : ∀ H : Subgroup Sq, (∃ s ∈ four, (H : Set Sq) = s) → ¬ H.Normal := by
    rintro H ⟨s, hs, e⟩ hN
    have m : ∀ x, x ∈ H ↔ x ∈ s := fun x => by rw [← SetLike.mem_coe, e, Finset.mem_coe]
    exact h4 s hs fun a ha g => (m _).mp (hN.conj_mem a ((m a).mpr ha) g)
  have or : ∀ H : Subgroup Sq,
      (∃ s ∈ six, (H : Set Sq) = s) ∨ ∃ s ∈ four, (H : Set Sq) = s := by
    intro H
    let s : Finset Sq := Finset.univ.filter (· ∈ H)
    have e : (H : Set Sq) = s := by ext; simp [s]
    rcases all s (by simp [s, H.one_mem]) (fun a ha b hb => by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at *
      exact H.mul_mem ha hb) with h | h
    · exact Or.inl ⟨s, h, e⟩
    · exact Or.inr ⟨s, h, e⟩
  refine ⟨fun H => ⟨fun h => (or H).resolve_right fun h' => n4 H h' h, n6 H⟩,
    fun H => ⟨fun h => (or H).resolve_left fun h' => h (n6 H h'), n4 H⟩, fun s hs => ?_,
    by decide +kernel, by decide +kernel⟩
  obtain ⟨h1, hm, hi⟩ := sub s hs
  exact ⟨{ carrier := s, one_mem' := h1, mul_mem' := fun {a b} ha hb => hm a ha b hb,
           inv_mem' := fun {a} ha => hi a ha }, rfl⟩

/-- `{e, (1 2)}` in `S₃`; the three things are called 0, 1, 2. -/
def swapPair : Subgroup (Perm (Fin 3)) where
  carrier := {σ | σ = 1 ∨ σ = swap 0 1}
  mul_mem' := fun {a b} => (by decide : ∀ a b : Perm (Fin 3), a = 1 ∨ a = swap 0 1 →
    b = 1 ∨ b = swap 0 1 → a * b = 1 ∨ a * b = swap 0 1) a b
  one_mem' := Or.inl rfl
  inv_mem' := fun {a} => (by decide : ∀ a : Perm (Fin 3), a = 1 ∨ a = swap 0 1 →
    a⁻¹ = 1 ∨ a⁻¹ = swap 0 1) a

/-- `{e, (1 2)}` is not normal in `S₃`. -/
theorem swapPair_not_normal : ¬ swapPair.Normal := fun h =>
  (by decide : ¬ (swap 1 2 * swap 0 1 * (swap 1 2)⁻¹ = (1 : Perm (Fin 3)) ∨
    swap 1 2 * swap 0 1 * (swap 1 2)⁻¹ = (swap 0 1 : Perm (Fin 3))))
    (h.conj_mem (swap 0 1) (Or.inr rfl) (swap 1 2))

/-- `grp.cosets.normal-subgroup#strangers`: two normal subgroups that meet only in `e` commute
element by element. In `S₃` there is exactly one subgroup of order 3; it is normal and meets
`{e, (1 2)}` only in `e`, but `(1 2)` and `(1 2 3)`, which lie in the two, do not commute. -/
theorem strangers :
    (∀ (G : Type*) [Group G] (M N : Subgroup G), M.Normal → N.Normal → M ⊓ N = ⊥ →
      ∀ m ∈ M, ∀ n ∈ N, m * n = n * m) ∧
    (∃ N : Subgroup (Perm (Fin 3)), Nat.card N = 3 ∧
      (∀ K : Subgroup (Perm (Fin 3)), Nat.card K = 3 → K = N) ∧ N.Normal ∧
      N ⊓ swapPair = ⊥ ∧ (swap 0 1 : Perm (Fin 3)) ∈ swapPair ∧ c[0, 1, 2] ∈ N ∧
      (swap 0 1 : Perm (Fin 3)) * c[0, 1, 2] ≠ c[0, 1, 2] * swap 0 1) := by
  refine ⟨fun G _ M N hM hN h m hm n hn =>
    Subgroup.commute_of_normal_of_disjoint M N hM hN (disjoint_iff.mpr h) m n hm hn,
    alternatingGroup (Fin 3), ?_, fun K hK => ?_, inferInstance, ?_, Or.inr rfl, ?_, by decide⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · have hle : K ≤ alternatingGroup (Fin 3) := fun x hx => by
      have h3 : x ^ 3 = 1 := by
        have := pow_card_eq_one' (x := (⟨x, hx⟩ : K))
        rw [hK] at this
        exact congrArg Subtype.val this
      rw [Perm.mem_alternatingGroup]
      exact (by decide : ∀ x : Perm (Fin 3), x ^ 3 = 1 → Perm.sign x = 1) x h3
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [hK, Nat.card_eq_fintype_card]; decide
  · refine (Subgroup.eq_bot_iff_forall _).mpr ?_
    rintro x ⟨hx, rfl | rfl⟩
    · rfl
    · exact absurd (Perm.mem_alternatingGroup.mp hx) (by decide)
  · rw [Perm.mem_alternatingGroup]; decide

/-- `grp.cosets.normal-subgroup#neighbours`: normal means that the normaliser is everything, and every
subgroup is normal in its normaliser. In `S₃` conjugation by `(1 2)` exchanges `(1 2 3)` and
`(1 3 2)`. The image of a normal subgroup is normal in the image of the group, but there is a
homomorphism and a normal subgroup whose image is not normal in the group where the map ends. -/
theorem neighbours :
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (∀ g, g ∈ Subgroup.normalizer (H : Set G) ↔ (fun h => g * h * g⁻¹) '' (H : Set G) = H) ∧
      (H.Normal ↔ Subgroup.normalizer (H : Set G) = ⊤) ∧
      H ≤ Subgroup.normalizer (H : Set G) ∧
      (H.subgroupOf (Subgroup.normalizer (H : Set G))).Normal) ∧
    ((swap 0 1 : Perm (Fin 3)) * c[0, 1, 2] * (swap 0 1)⁻¹ = c[0, 2, 1] ∧
      (swap 0 1 : Perm (Fin 3)) * c[0, 2, 1] * (swap 0 1)⁻¹ = c[0, 1, 2]) ∧
    (∀ (G K : Type*) [Group G] [Group K] (f : G →* K) (N : Subgroup G), N.Normal →
      N.map f ≤ f.range ∧ ((N.map f).subgroupOf f.range).Normal) ∧
    (∃ (G K : Type) (_ : Group G) (_ : Group K) (f : G →* K) (N : Subgroup G),
      N.Normal ∧ ¬ (N.map f).Normal) := by
  refine ⟨fun G _ H => ⟨fun g => ?_, Subgroup.normalizer_eq_top_iff.symm, Subgroup.le_normalizer,
    inferInstance⟩, by decide, fun G K _ _ f N hN => ⟨?_, ⟨?_⟩⟩,
    swapPair, Perm (Fin 3), inferInstance, inferInstance, swapPair.subtype, ⊤, inferInstance, ?_⟩
  · rw [Subgroup.mem_normalizer_iff_map_conj_eq, ← SetLike.coe_set_eq]
    rfl
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨_, _⟩ ⟨x, hx, rfl⟩ ⟨_, g, rfl⟩
    exact ⟨g * x * g⁻¹, hN.conj_mem x hx g, by simp⟩
  · rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact swapPair_not_normal

end Arche.Drills.Claims.NormalSubgroup
