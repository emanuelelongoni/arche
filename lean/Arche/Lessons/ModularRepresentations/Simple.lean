import Arche.Lessons.ModularRepresentations.Shared
import Arche.Lessons.NoncommutativeRings.Wedderburn
import Arche.Lessons.NoncommutativeRings.RadicalAlgebra

namespace Arche.Lessons.ModularRepresentations.Simple

open MonoidAlgebra Module Shared
noncomputable section
universe u v w

/-! ### Step 1: powers of `p` are additive up to commutators -/
section Powers
variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharP K p]
  (A : Type*) [Ring A] [Algebra K A]

/-- `[A, A]`, the space spanned by all `ab - ba`. -/
def comm : Submodule K A := Submodule.span K {z | ∃ a b : A, z = a * b - b * a}

variable {A}
omit [CharP K p] [Fact p.Prime] in
theorem sub_mem_comm (a b : A) : a * b - b * a ∈ comm K A := Submodule.subset_span ⟨a, b, rfl⟩

/-- `(a + b)^n` is the sum of all words of length `n`. -/
theorem add_pow_words (x : Bool → A) (n : ℕ) :
    (x true + x false) ^ n = ∑ w : Fin n → Bool, (List.ofFn fun i => x (w i)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.prod_cons, ← Finset.mul_sum, add_mul]

omit [CharP K p] [Fact p.Prime] in
/-- The words `uv` and `vu` differ by a commutator: here for a rotation by one letter. -/
theorem rotate_word (n : ℕ) (w : Fin (n + 1) → A) :
    (List.ofFn fun i => w (i + 1)).prod - (List.ofFn w).prod ∈ comm K A := by
  have e : (List.ofFn fun i => w (i + 1)).prod = (List.ofFn fun i : Fin n => w i.succ).prod * w 0 := by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    congr 1
    · congr 2
      funext i
      rw [Fin.coeSucc_eq_succ]
    · rw [Fin.last_add_one]
  rw [e, List.ofFn_succ, List.prod_cons]
  exact sub_mem_comm K _ _

open scoped Fin.NatCast in
/-- The words that are not `a^p` or `b^p` fall into rotation classes of `p` words. So a function on
the words that is constant under rotation, with values where `p` is `0`, has the sum over the two
constant words. -/
theorem sum_words {Q : Type*} [AddCommGroup Q] (pQ : ∀ q : Q, p • q = 0) (n : ℕ) (hn : n + 1 = p)
    (f : (Fin (n + 1) → Bool) → Q) (hf : ∀ w, f (fun i => w (i + 1)) = f w) :
    ∑ w, f w = f (fun _ => true) + f (fun _ => false) := by
  classical
  let σ (w : Fin (n + 1) → Bool) : Fin (n + 1) → Bool := fun i => w (i + 1)
  have iter (k : ℕ) (w : Fin (n + 1) → Bool) : σ^[k] w = fun i => w (i + (k : Fin (n + 1))) := by
    induction k generalizing w with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, ih]
      funext i
      change w (i + (k : Fin (n + 1)) + 1) = _
      rw [Nat.cast_succ, add_assoc]
  have σn (w) : σ^[n + 1] w = w := by
    rw [iter]
    funext i
    rw [Fin.natCast_self, add_zero]
  have σp (w) : σ^[p] w = w := (congrArg (fun k => σ^[k] w) hn).symm.trans (σn w)
  have const (w : Fin (n + 1) → Bool) (h : σ w = w) : w = fun _ => w 0 := by
    funext i
    have hk (k : ℕ) : σ^[k] w = w := Function.iterate_fixed h k
    have := congrFun ((iter i.val w).symm.trans (hk i.val)) 0
    simpa using this
  have rest : ∑ w with σ w ≠ w, f w = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f)
      (t := (Finset.univ : Finset (Fin (n + 1) → Bool)).image f)
      (fun w _ => Finset.mem_image_of_mem f (Finset.mem_univ w))]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2, Finset.sum_const]
    let T := {w : Fin (n + 1) → Bool // σ w ≠ w ∧ f w = q}
    have inj : Function.Injective σ := fun a b h => by
      have := congrArg (σ^[n]) h
      rwa [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, σn, σn] at this
    let τ : T → T := fun w => ⟨σ w.1, fun h => w.2.1 (inj h), (hf w.1).trans w.2.2⟩
    have τv (k : ℕ) (w : T) : (τ^[k] w).1 = σ^[k] w.1 := by
      induction k generalizing w with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
    have cong := Equiv.Perm.card_fixedPoints_modEq (f := τ) (p := p) (n := 1)
      (by funext w; exact Subtype.ext ((τv _ w).trans (by rw [pow_one, σp]; rfl)))
    have none : IsEmpty (Function.fixedPoints τ) :=
      ⟨fun w => w.1.2.1 (congrArg Subtype.val w.2)⟩
    rw [Fintype.card_eq_zero (α := Function.fixedPoints τ)] at cong
    obtain ⟨m, hm⟩ := Nat.modEq_zero_iff_dvd.mp cong
    have c : (Finset.filter (fun w => f w = q) (Finset.filter (fun w => σ w ≠ w) Finset.univ)).card
        = Fintype.card T := by
      rw [Finset.filter_filter, Fintype.card_subtype]
    rw [c, hm, mul_smul, pQ]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun w => σ w = w), rest, add_zero]
  have two : (Finset.univ.filter fun w => σ w = w) = {fun _ => true, fun _ => false} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rw [const w h]
      cases w 0 <;> simp
    · rintro (rfl | rfl) <;> rfl
  rw [two, Finset.sum_pair (fun h => by simpa using congrFun h 0)]

/-- `(a + b)^p - a^p - b^p ∈ [A, A]`. -/
theorem add_pow_mem (a b : A) : (a + b) ^ p - a ^ p - b ^ p ∈ comm K A := by
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = p := ⟨p - 1, Nat.sub_add_cancel (Fact.out : p.Prime).one_le⟩
  let x : Bool → A := fun t => if t then a else b
  have h := sum_words p (Q := A ⧸ comm K A) (fun q => by
      rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]) n hn
    (fun w => (comm K A).mkQ (List.ofFn fun i => x (w i)).prod)
    (fun w => (Submodule.Quotient.eq _).mpr (rotate_word K n fun i => x (w i)))
  rw [← map_sum, ← add_pow_words x, ← map_add] at h
  have h := (Submodule.Quotient.eq _).mp h
  simp only [List.ofFn_const, List.prod_replicate, hn, x, ite_true, Bool.false_eq_true, ite_false] at h
  rwa [sub_sub]

omit [Fact p.Prime] in
theorem mul_pow_rotate (a b : A) (n : ℕ) : (b * a) ^ (n + 1) = b * (a * b) ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ih, pow_succ' (a * b)]; simp only [mul_assoc]

/-- `x^p ∈ [A, A]` for `x ∈ [A, A]`. -/
theorem pow_mem {x : A} (hx : x ∈ comm K A) : x ^ p ∈ comm K A := by
  have hp := (Fact.out : p.Prime)
  induction hx using Submodule.span_induction with
  | zero => rw [zero_pow hp.ne_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    have := (comm K A).add_mem ((comm K A).add_mem (add_pow_mem p K x y) hy) hx
    simpa using this
  | smul c x _ hx => rw [smul_pow]; exact (comm K A).smul_mem _ hx
  | mem x h =>
    obtain ⟨a, b, rfl⟩ := h
    have h1 := add_pow_mem p K (a * b) (-(b * a))
    have neg : (-(b * a)) ^ p = -(b * a) ^ p := by
      have := smul_pow (-1 : K) (b * a) p
      have hc : (-1 : K) ^ p = -1 := neg_one_pow_char K p
      rwa [hc, neg_one_smul, neg_one_smul] at this
    obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
    have h2 : (a * b) ^ p - (b * a) ^ p ∈ comm K A := by
      have h := sub_mem_comm K a (b * (a * b) ^ n)
      rwa [← mul_assoc, ← pow_succ', ← mul_pow_rotate, ← hn] at h
    rw [neg, ← sub_eq_add_neg] at h1
    have := (comm K A).add_mem h1 h2
    convert this using 1
    abel

theorem pow_mem_iter {x : A} {n m : ℕ} (hx : x ^ p ^ n ∈ comm K A) (h : n ≤ m) :
    x ^ p ^ m ∈ comm K A := by
  induction m, h using Nat.le_induction with
  | base => exact hx
  | succ m _ ih => rw [pow_succ, pow_mul]; exact pow_mem p K ih

theorem pow_congr {x y : A} (h : x - y ∈ comm K A) : x ^ p - y ^ p ∈ comm K A := by
  have a := add_pow_mem p K y (x - y)
  have b := (comm K A).add_mem a (pow_mem p K h)
  simpa using b

/-- Powers of `p^n` are additive modulo `[A, A]`. -/
theorem pow_congr_iter {x y : A} (h : x - y ∈ comm K A) (n : ℕ) :
    x ^ p ^ n - y ^ p ^ n ∈ comm K A := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [pow_succ, pow_mul, pow_mul]; exact pow_congr p K ih

theorem add_pow_iter (x y : A) (n : ℕ) :
    (x + y) ^ p ^ n - (x ^ p ^ n + y ^ p ^ n) ∈ comm K A := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := pow_congr p K ih
    have b := add_pow_mem p K (x ^ p ^ n) (y ^ p ^ n)
    have := (comm K A).add_mem a b
    rw [pow_succ, pow_mul, pow_mul, pow_mul]
    convert this using 1
    abel

theorem sum_pow_iter {ι : Type*} (s : Finset ι) (x : ι → A) (n : ℕ) :
    (∑ i ∈ s, x i) ^ p ^ n - ∑ i ∈ s, x i ^ p ^ n ∈ comm K A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, sub_zero,
      zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)]
    exact zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have := (comm K A).add_mem (add_pow_iter p K (x i) (∑ i ∈ s, x i) n) ih
    convert this using 1
    abel

variable (A) in
/-- `S(A)`, the set of all `x` with `x^(p^n) ∈ [A, A]` for some `n`. It is a subspace. -/
def S : Submodule K A where
  carrier := {x | ∃ n, x ^ p ^ n ∈ comm K A}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, ?_⟩
    have := (comm K A).add_mem (add_pow_iter p K x y (max n m)) ((comm K A).add_mem
      (pow_mem_iter p K hn (le_max_left n m)) (pow_mem_iter p K hm (le_max_right n m)))
    simpa using this
  smul_mem' := by
    rintro c x ⟨n, hn⟩
    exact ⟨n, by rw [smul_pow]; exact (comm K A).smul_mem _ hn⟩

theorem comm_le_S : comm K A ≤ S p K A := fun x hx => ⟨0, by simpa using hx⟩

omit [CharP K p] [Fact p.Prime] in
/-- A multiplicative linear map sends commutators to commutators. -/
theorem map_comm {B : Type*} [Ring B] [Algebra K B] (f : A →ₗ[K] B)
    (hf : ∀ a b, f (a * b) = f a * f b) {x : A} (hx : x ∈ comm K A) : f x ∈ comm K B := by
  have : comm K A ≤ (comm K B).comap f := Submodule.span_le.mpr (by
    rintro _ ⟨a, b, rfl⟩
    change f _ ∈ comm K B
    rw [map_sub, hf, hf]
    exact sub_mem_comm K _ _)
  exact this hx

omit [CharP K p] [Fact p.Prime] in
theorem lift_comm {B : Type*} [Ring B] [Algebra K B] (f : A →ₐ[K] B) (hf : Function.Surjective f)
    {y : B} (hy : y ∈ comm K B) : ∃ x ∈ comm K A, f x = y := by
  have : comm K B ≤ (comm K A).map f.toLinearMap := Submodule.span_le.mpr (by
    rintro _ ⟨a, b, rfl⟩
    obtain ⟨a, rfl⟩ := hf a
    obtain ⟨b, rfl⟩ := hf b
    exact ⟨_, sub_mem_comm K a b, by simp⟩)
  exact this hy

end Powers

/-! ### Step 2: the dimension of `A / S(A)` is the number of simple modules -/
section Matrices
variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharP K p]

omit [CharP K p] [Fact p.Prime] in
/-- Every matrix is its trace times `E₀₀` modulo commutators. -/
theorem matrix_mod {n : ℕ} [NeZero n] (y : Matrix (Fin n) (Fin n) K) :
    y - Matrix.single 0 0 y.trace ∈ comm K (Matrix (Fin n) (Fin n) K) := by
  have unit (i j : Fin n) (c : K) : Matrix.single i j c - (if i = j then Matrix.single 0 0 c else 0) ∈
      comm K (Matrix (Fin n) (Fin n) K) := by
    by_cases h : i = j
    · subst j
      have := sub_mem_comm K (Matrix.single i (0 : Fin n) c) (Matrix.single 0 i 1)
      simpa using this
    · have := sub_mem_comm K (Matrix.single i i c) (Matrix.single i j (1 : K))
      simpa [h, Ne.symm h] using this
  have e : y - Matrix.single 0 0 y.trace =
      ∑ i, ∑ j, (Matrix.single i j (y i j) - if i = j then Matrix.single 0 0 (y i j) else 0) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Matrix.matrix_eq_sum_single]
    congr 1
    simp [Matrix.trace, Matrix.single, ← Matrix.ext_iff, Matrix.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => unit i j _

omit [CharP K p] [Fact p.Prime] in
theorem trace_of_comm {n : ℕ} {y : Matrix (Fin n) (Fin n) K} (h : y ∈ comm K _) : y.trace = 0 := by
  have : comm K (Matrix (Fin n) (Fin n) K) ≤ LinearMap.ker (Matrix.traceLinearMap (Fin n) K K) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨a, b, rfl⟩
      simp [Matrix.trace_mul_comm a b])
  exact this h

/-- `S(M_n(K))` consists of matrices of trace 0. -/
theorem trace_of_S {n : ℕ} [NeZero n] {y : Matrix (Fin n) (Fin n) K}
    (h : y ∈ S p K (Matrix (Fin n) (Fin n) K)) : y.trace = 0 := by
  obtain ⟨m, hm⟩ := h
  have a := pow_congr_iter p K (matrix_mod K y) m
  have pw (c : K) (k : ℕ) : (Matrix.single (0 : Fin n) (0 : Fin n) c) ^ (k + 1) = Matrix.single 0 0 (c ^ (k + 1)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Matrix.single_mul_single_same, ← pow_succ]
  obtain ⟨k, hk⟩ : ∃ k, p ^ m = k + 1 :=
    ⟨p ^ m - 1, (Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).symm⟩
  have b := trace_of_comm K ((comm K (Matrix (Fin n) (Fin n) K)).sub_mem hm a)
  rw [sub_sub_cancel, hk, pw, Matrix.trace_single_eq_same] at b
  exact pow_eq_zero_iff (by omega) |>.mp b

end Matrices

section Count
variable (p : ℕ) [Fact p.Prime] (K : Type v) [Field K] [CharP K p]

/-- Step 2, the dimension: if `A → ∏ M_{d i}(K)` is surjective with a nilpotent kernel, then
`A / S(A)` has dimension the number of blocks. -/
theorem finrank_S {A : Type*} [Ring A] [Algebra K A] {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    (f : A →ₐ[K] ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hf : Function.Surjective f) {r : ℕ}
    (nil : ∀ x, f x = 0 → x ^ r = 0) : finrank K (A ⧸ S p K A) = k := by
  classical
  let T : A →ₗ[K] (Fin k → K) := LinearMap.pi fun i =>
    (Matrix.traceLinearMap (Fin (d i)) K K).comp ((LinearMap.proj i).comp f.toLinearMap)
  have hT (x i) : T x i = (f x i).trace := rfl
  have sT : Function.Surjective T := fun c => by
    obtain ⟨x, hx⟩ := hf fun i => Matrix.single 0 0 (c i)
    exact ⟨x, by funext i; rw [hT, hx, Matrix.trace_single_eq_same]⟩
  have ker : LinearMap.ker T = S p K A := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      -- every block has trace 0, so `f x` is a sum of commutators
      have hx : f x ∈ comm K (∀ i, Matrix (Fin (d i)) (Fin (d i)) K) := by
        rw [← Finset.univ_sum_single (f x)]
        refine Submodule.sum_mem _ fun i _ => ?_
        have t : (f x i).trace = 0 := congrFun h i
        have m := matrix_mod K (f x i)
        rw [t, Matrix.single_zero, sub_zero] at m
        exact map_comm K (LinearMap.single K (fun i => Matrix (Fin (d i)) (Fin (d i)) K) i)
          (fun a b => Pi.single_mul (α := fun i => Matrix (Fin (d i)) (Fin (d i)) K) i a b) m
      obtain ⟨c, hc, e⟩ := lift_comm K f hf hx
      -- `x = c + j` with `j` in the kernel
      have j0 : (x - c) ^ r = 0 := nil _ (by rw [map_sub, e, sub_self])
      have jS : x - c ∈ S p K A := ⟨r, by
        rw [pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le j0]
        exact zero_mem _⟩
      have := (S p K A).add_mem jS (comm_le_S p K hc)
      rwa [sub_add_cancel] at this
    · rintro ⟨n, hn⟩
      funext i
      refine trace_of_S p K ⟨n, ?_⟩
      have := map_comm K ((LinearMap.proj i).comp f.toLinearMap)
        (fun a b => by simp) hn
      simpa using this
  rw [← ker, (T.quotKerEquivOfSurjective sT).finrank_eq, finrank_fin_fun]

open NoncommutativeRings in
/-- Step 2: an algebra of finite dimension over an algebraically closed field has a finite complete
list of simple modules, and their number is the dimension of `A / S(A)`. -/
theorem simple_list [IsAlgClosed K] (A : Type (max v w)) [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    ∃ (T : Fin (finrank K (A ⧸ S p K A)) → Type (max v w)) (_ : ∀ i, AddCommGroup (T i))
      (_ : ∀ i, Module A (T i)), IsSimpleList A T := by
  obtain ⟨⟨r, hr⟩, -, -, ss⟩ := RadicalAlgebra.structureTheorem (A := A) K
  let J := Ring.jacobson A
  let π : A →ₐ[K] A ⧸ J := Ideal.Quotient.mkₐ K J
  have sπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : FiniteDimensional K (A ⧸ J) := Module.Finite.of_surjective π.toLinearMap sπ
  obtain ⟨k, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (A ⧸ J)
  have dim := finrank_S p K (e.toAlgHom.comp π) (e.surjective.comp sπ) (r := r) (fun x hx => by
    have h0 : π x = 0 := e.injective (by rw [map_zero]; exact hx)
    have hJ : x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have := Ideal.pow_mem_pow hJ r
    rwa [show J ^ r = 0 from hr] at this)
  rw [dim]
  let B : Wedderburn.Blocks (A ⧸ J) :=
    { k := k
      D := fun _ => ULift.{w} K
      d := d
      div := fun _ => inferInstance
      pos := hd
      e := e.toRingEquiv.trans (RingEquiv.piCongrRight fun i =>
        (ULift.ringEquiv (R := K)).symm.mapMatrix) }
  let act (i : Fin k) : Module A (B.Col i) := Module.compHom _ π.toRingHom
  have sr : RingHomSurjective (π.toRingHom) := ⟨sπ⟩
  refine ⟨B.Col, inferInstance, act, ⟨fun i => ?_, ?_, ?_⟩⟩
  · let l : B.Col i →ₛₗ[π.toRingHom] B.Col i :=
      { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact (l.isSimpleModule_iff_of_bijective Function.bijective_id).mpr (B.simple i)
  · rintro i j ⟨g⟩
    exact B.distinct i j
      { g with
        map_smul' := fun a x => by
          obtain ⟨a, rfl⟩ := sπ a
          exact g.map_smul a x }
  · intro m hm
    have simp' : IsSimpleModule A (A ⧸ m) := isSimpleModule_iff_isCoatom.mpr hm
    -- `J` acts as `0` on a simple module
    have kill := IsSemisimpleModule.jacobson_le_annihilator A (A ⧸ m)
    have tor : Module.IsTorsionBySet A (A ⧸ m) (J : Set A) := fun x a =>
      Module.mem_annihilator.mp (kill a.2) x
    let : Module (A ⧸ J) (A ⧸ m) := tor.module
    let l : (A ⧸ m) →ₛₗ[π.toRingHom] (A ⧸ m) :=
      { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have : IsSimpleModule (A ⧸ J) (A ⧸ m) :=
      (l.isSimpleModule_iff_of_bijective Function.bijective_id).mp simp'
    obtain ⟨i, ⟨g⟩, -⟩ := B.classify (A ⧸ m)
    exact ⟨i, ⟨{ g with map_smul' := fun a x => g.map_smul (π a) x }⟩⟩

end Count

/-! ### Steps 3 and 4: the dimension by classes -/
section Classes
variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p] (G : Type v) [Group G]

theorem conj_mem (g h : G) : (single (h * g * h⁻¹) 1 - single g 1 : K[G]) ∈ comm K K[G] := by
  have := sub_mem_comm K (single (h * g) 1 : K[G]) (single h⁻¹ 1)
  simpa [single_mul_single] using this

/-- Step 3: `g = us = su` with `s` p-regular and `u` of order a power of `p`; then
`g - s ∈ S(K[G])`. -/
theorem exists_regular [Finite G] (g : G) : ∃ s : G, ¬ p ∣ orderOf s ∧
    (single g 1 - single s 1 : K[G]) ∈ S p K K[G] := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
  have cop : Nat.Coprime (p ^ n) m := Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)
  obtain ⟨t, t0, t1⟩ := Nat.chineseRemainder cop 0 1
  let s := g ^ t
  have sm : s ^ m = 1 := by
    rw [← pow_mul]
    refine orderOf_dvd_iff_pow_eq_one.mp ?_
    rw [e]
    exact mul_dvd_mul (Nat.modEq_zero_iff_dvd.mp t0) dvd_rfl
  have sp : s ^ p ^ n = g ^ p ^ n := by
    rw [← pow_mul]
    refine pow_eq_pow_iff_modEq.mpr ?_
    rw [e, mul_comm t]
    simpa using Nat.ModEq.mul_left' (p ^ n) t1
  refine ⟨s, fun h => hm (h.trans (orderOf_dvd_of_pow_eq_one sm)), n, ?_⟩
  have : CharP K[G] p := charP_of_injective_algebraMap (algebraMap K K[G]).injective p
  have c : Commute (single g 1 : K[G]) (single s 1) := by
    change _ * _ = _ * _
    rw [single_mul_single, single_mul_single, ← pow_succ, ← pow_succ']
  rw [sub_pow_char_pow_of_commute (p := p) (h := c), single_pow, single_pow, one_pow, sp, sub_self]
  exact zero_mem _

/-- The sum of the coefficients over a conjugacy class. -/
def classSum [Fintype G] [DecidableEq (ConjClasses G)] (c : ConjClasses G) : K[G] →ₗ[K] K where
  toFun x := ∑ g, if ConjClasses.mk g = c then x.coeff g else 0
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
  map_smul' a x := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp

variable {G} in
theorem classSum_single [Fintype G] [DecidableEq (ConjClasses G)] (c : ConjClasses G) (g : G) (a : K) :
    classSum K G c (single g a) = if ConjClasses.mk g = c then a else 0 := by
  classical
  change ∑ h, _ = _
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hh; simp [Ne.symm hh]
  · simp

variable {G} in
/-- In every element of `[A, A]` the coefficients of one conjugacy class have the sum 0. -/
theorem classSum_comm [Fintype G] [DecidableEq (ConjClasses G)] (c : ConjClasses G) {x : K[G]}
    (hx : x ∈ comm K K[G]) : classSum K G c x = 0 := by
  have : comm K K[G] ≤ LinearMap.ker (classSum K G c) := Submodule.span_le.mpr (by
    rintro _ ⟨a, b, rfl⟩
    change classSum K G c _ = 0
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [add_mul, mul_add, add_sub_add_comm, map_add, hx, hy, add_zero]
    | single g r =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [add_mul, mul_add, add_sub_add_comm, map_add, hx, hy, add_zero]
      | single h s =>
        have e : ConjClasses.mk (g * h) = ConjClasses.mk (h * g) :=
          ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, by group⟩)
        rw [single_mul_single, single_mul_single, map_sub, classSum_single, classSum_single, e,
          mul_comm r s, sub_self])
  exact this hx

/-- Steps 3 and 4: the classes of p-regular elements give a basis of `A / S(A)`. -/
theorem finrank_classes [Finite G] :
    finrank K (K[G] ⧸ S p K K[G]) = Nat.card (RegularClasses p G) := by
  classical
  have hp := (Fact.out : p.Prime)
  let := Fintype.ofFinite G
  have : Finite (RegularClasses p G) := Subtype.finite
  let := Fintype.ofFinite (RegularClasses p G)
  choose r hr reg using fun c : RegularClasses p G => c.2
  let b : RegularClasses p G → K[G] ⧸ S p K K[G] := fun c => (S p K K[G]).mkQ (single (r c) 1)
  have ind : LinearIndependent K b := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hx : ∑ c, a c • (single (r c) 1 : K[G]) ∈ S p K K[G] := by
      refine (Submodule.Quotient.mk_eq_zero _).mp ?_
      change (S p K K[G]).mkQ _ = 0
      rw [map_sum]
      simpa only [map_smul] using ha
    obtain ⟨n₀, hn⟩ := hx
    -- a large `n` with `g_i^(p^n) = g_i` for all `i`
    let N := ∏ c, orderOf (r c)
    have cop : Nat.Coprime p N := Nat.Coprime.prod_right fun c _ =>
      (Nat.Prime.coprime_iff_not_dvd hp).mpr (reg c)
    have Npos : 0 < N := Finset.prod_pos fun c _ => orderOf_pos _
    let n := N.totient * n₀
    have big : n₀ ≤ n := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr Npos)
    have one : p ^ n ≡ 1 [MOD N] := by
      have := (Nat.ModEq.pow_totient cop).pow n₀
      rwa [one_pow, ← pow_mul] at this
    have fix (c) : r c ^ p ^ n = r c := by
      conv_rhs => rw [← pow_one (r c)]
      exact pow_eq_pow_iff_modEq.mpr 
        (one.of_dvd (Finset.dvd_prod_of_mem (fun c => orderOf (r c)) (Finset.mem_univ c)))
    have h1 := (comm K K[G]).sub_mem (pow_mem_iter p K hn big)
      (sum_pow_iter p K Finset.univ (fun c => a c • (single (r c) 1 : K[G])) n)
    rw [sub_sub_cancel] at h1
    simp only [smul_pow, single_pow, one_pow, fix] at h1
    intro c
    have h2 := classSum_comm K c.1 h1
    rw [map_sum, Finset.sum_eq_single c] at h2
    · rw [map_smul, classSum_single, ite_eq_left (hr c), smul_eq_mul, mul_one] at h2
      exact (pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero)).mp h2
    · intro d _ hd
      rw [map_smul, classSum_single, ite_eq_right (fun h => hd (Subtype.ext ((hr d).symm.trans h))),
        smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have span : ⊤ ≤ Submodule.span K (Set.range b) := by
    intro z _
    obtain ⟨x, rfl⟩ := (S p K K[G]).mkQ_surjective z
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)
    | single g a =>
      obtain ⟨s, hs, hgs⟩ := exists_regular p K G g
      let c : RegularClasses p G := ⟨ConjClasses.mk s, s, rfl, hs⟩
      obtain ⟨h, hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hr c))
      have e1 := comm_le_S p K (conj_mem K G (r c) h)
      rw [hh] at e1
      have e2 := (S p K K[G]).add_mem hgs e1
      rw [sub_add_sub_cancel] at e2
      have e3 : (S p K K[G]).mkQ (single g 1) = b c := (Submodule.Quotient.eq _).mpr e2
      have e4 : (single g a : K[G]) = a • single g 1 := by rw [smul_single, smul_eq_mul, mul_one]
      rw [e4, map_smul, e3]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  rw [finrank_eq_card_basis (Basis.mk ind span), Nat.card_eq_fintype_card]

/-- grp.modular-representations.simple.proof (Brauer): there is a complete list of the simple
`K[G]`-modules without repetition whose length is the number of conjugacy classes of p-regular
elements, and every complete list has this length. -/
theorem brauer [IsAlgClosed K] [Finite G] :
    (∃ (T : Fin (Nat.card (RegularClasses p G)) → Type (max u v)) (_ : ∀ i, AddCommGroup (T i))
      (_ : ∀ i, Module K[G] (T i)), IsSimpleList K[G] T) ∧
    ∀ (ι : Type w) (T : ι → Type (max u v)) [∀ i, AddCommGroup (T i)] [∀ i, Module K[G] (T i)],
      IsSimpleList K[G] T → Nat.card ι = Nat.card (RegularClasses p G) := by
  have h := simple_list.{u, v} p K K[G]
  rw [finrank_classes p K G] at h
  refine ⟨h, fun ι T _ _ hT => ?_⟩
  obtain ⟨T', _, _, hT'⟩ := h
  obtain ⟨f, -⟩ := hT.equiv hT'
  rw [Nat.card_congr f, Nat.card_fin]

end Classes
end
end Arche.Lessons.ModularRepresentations.Simple
