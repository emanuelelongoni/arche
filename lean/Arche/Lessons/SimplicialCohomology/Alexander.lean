import Arche.Lessons.SimplicialCohomology.ReducedChains

/-! The homology of a complex and the cohomology of the complex of the complements of its missing
sets. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.Alexander
open Finset Arche.Lessons.Simplicial.Chains ReducedChains

variable {R : Type} [CommRing R] {V : Type}

/-- The complex `K^∨` of the sets whose complement is not in `K`. It contains `∅`, since `V ∉ K`. -/
def dualComplex [Fintype V] [DecidableEq V] (K : Complex V) (h : univ ∉ K.faces) : Complex V where
  faces := {s | sᶜ ∉ K.faces}
  empty := by simpa using h
  down := fun hs sub g => hs (K.down g (compl_subset_compl.mpr sub))

section dual
variable [Fintype V] [DecidableEq V] (K : Complex V) (h : univ ∉ K.faces)

/-- `K^∨` is again a set of proper subsets, since `∅ ∈ K`. -/
lemma dual_proper : univ ∉ (dualComplex K h).faces := fun g => g (by simpa using K.empty)

/-- And `K^∨∨ = K`. -/
lemma dual_dual : dualComplex (dualComplex K h) (dual_proper K h) = K := by
  have eq : ∀ {L N : Complex V}, L.faces = N.faces → L = N := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ e
    obtain rfl : f = g := e
    rfl
  refine eq (Set.ext fun s => ?_)
  change ¬ sᶜᶜ ∉ K.faces ↔ _
  rw [not_not, compl_compl]
end dual

section maps
variable {A B D A' B' D' : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup D] [Module R D] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
  [AddCommGroup D'] [Module R D'] {a : A →ₗ[R] B} {b : B →ₗ[R] D} {a' : A' →ₗ[R] B'} {b' : B' →ₗ[R] D'}

variable (a b) in
/-- The class of an element of the kernel. -/
def cl : LinearMap.ker b →ₗ[R] Mid a b := Submodule.mkQ _
lemma cl_onto : Function.Surjective (cl a b) := Submodule.mkQ_surjective _
lemma cl_zero {z : LinearMap.ker b} : cl a b z = 0 ↔ ∃ x, a x = z.val :=
  Submodule.Quotient.mk_eq_zero _

/-- If the maps agree up to the factor `-1`, the homology groups agree. -/
def agree (p : A ≃ₗ[R] A') (q : B ≃ₗ[R] B') (r : D ≃ₗ[R] D') (h : ∀ x, q (a x) = -a' (p x))
    (g : ∀ x, r (b x) = -b' (q x)) : Mid a b ≃ₗ[R] Mid a' b' := by
  have k : (LinearMap.ker b).map (q : B →ₗ[R] B') = LinearMap.ker b' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := g x
      rw [show b x = 0 from hx, map_zero, eq_comm, neg_eq_zero] at this
      exact this
    · intro hy
      refine ⟨q.symm y, r.injective ?_, q.apply_symm_apply y⟩
      rw [g, q.apply_symm_apply, show b' y = 0 from hy, neg_zero, map_zero]
  refine Submodule.Quotient.equiv _ _ ((q.submoduleMap _).trans (LinearEquiv.ofEq _ _ k)) ?_
  ext z
  constructor
  · rintro ⟨y, ⟨x, hx⟩, rfl⟩
    refine ⟨-p x, ?_⟩
    rw [map_neg, ← h, hx]; rfl
  · rintro ⟨x, hx⟩
    have e : q (a (-p.symm x)) = z.val := by
      rw [h, map_neg p, p.apply_symm_apply, map_neg a', neg_neg, hx]; rfl
    refine ⟨⟨a (-p.symm x), r.injective ?_⟩, ⟨_, rfl⟩, Subtype.ext e⟩
    rw [g, e, map_zero, show b' z.val = 0 from z.property, neg_zero]

/-- Two images of one module are isomorphic if the same elements are sent to 0. -/
def sameKernel (f : A →ₗ[R] B) (g : A →ₗ[R] D) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : ∀ x, f x = 0 ↔ g x = 0) : B ≃ₗ[R] D :=
  (f.quotKerEquivOfSurjective hf).symm.trans ((Submodule.quotEquivOfEq _ _
    (Submodule.ext h)).trans (g.quotKerEquivOfSurjective hg))
end maps

section missing
variable [Finite V] [LinearOrder V] (K : Complex V)

/-- The complex `F` of all subsets of `V`. -/
def full (V : Type) [Finite V] : Complex V := ⟨Set.univ, trivial, fun _ _ => trivial⟩

lemma into (i : ℤ) : Cr R K i ≤ Cr R (full V) i :=
  Submodule.span_mono fun _ ⟨l, h, _, e⟩ => ⟨l, h, trivial, e⟩

variable (R) in
/-- The quotient `Q = C̃(F)/C̃(K)` in the degree `i`. -/
abbrev Q (i : ℤ) := Cr R (full V) i ⧸ (Cr R K i).comap (Cr R (full V) i).subtype

variable (R) in
/-- The boundary map of `Q`. -/
def bdQ {i j : ℤ} (h : j + 1 = i) : Q R K i →ₗ[R] Q R K j :=
  Submodule.mapQ _ _ (bdy R (full V) h) fun _ hx => ReducedChains.d_mem h hx

variable (R) in
/-- `H_i(Q)`. -/
abbrev HQ (i : ℤ) := Mid (bdQ R K (rfl : i + 1 = i + 1)) (bdQ R K (sub_add_cancel i 1))

/-- `F` is a cone, so each cycle is a boundary, also in the degrees `≤ -1`. -/
lemma cone [Nonempty V] {i : ℤ} {x : E R V} (hx : x ∈ Cr R (full V) i) (h : d R x = 0) :
    ∃ y ∈ Cr R (full V) (i+1), d R y = x := by
  obtain ⟨a⟩ := ‹Nonempty V›
  refine ⟨vtx R a * x, ?_, by rw [d_join, h, mul_zero, sub_zero]⟩
  clear h
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, _, rfl⟩ := hx
    exact Submodule.subset_span ⟨a :: l, by simp [hl], trivial, rfl⟩
  | zero => simp
  | add x y _ _ u v => rw [mul_add]; exact Submodule.add_mem _ u v
  | smul r x _ u => rw [mul_smul_comm]; exact Submodule.smul_mem _ r u

/-- The chains of `F` whose boundary lies in `K`. They represent the cycles of `Q`. -/
def W (i : ℤ) : Submodule R (Cr R (full V) (i+1)) :=
  (Cr R K i).comap ((d R).comp (Cr R (full V) (i+1)).subtype)

/-- Step 1. `H̃_i(K) ≅ H_{i+1}(Q)`: a chain `c` of `F` whose boundary lies in `K` represents a cycle
of `Q`, and it is sent to the class of `∂c`. -/
def step1 [Nonempty V] (i : ℤ) : Hr R K i ≃ₗ[R] HQ R K (i+1) := by
  -- the class of `∂c`
  let u : W (R := R) K i →ₗ[R] LinearMap.ker (bdy R K (sub_add_cancel i 1)) :=
    { toFun := fun c => ⟨⟨d R c.val.val, c.property⟩, LinearMap.mem_ker.mpr
        (Subtype.ext (dd c.val.property))⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add (d R) x.val.val y.val.val))
      map_smul' := fun r x => Subtype.ext (Subtype.ext (map_smul (d R) r x.val.val)) }
  -- the class of `c` in `Q`
  let v : W (R := R) K i →ₗ[R] LinearMap.ker (bdQ R K (sub_add_cancel (i+1) 1)) :=
    { toFun := fun c => ⟨Submodule.Quotient.mk c.val, LinearMap.mem_ker.mpr
        ((Submodule.Quotient.mk_eq_zero _).mpr (by
          change d R c.val.val ∈ Cr R K (i+1-1)
          rw [add_sub_cancel_right]; exact c.property))⟩
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl }
  let f : W (R := R) K i →ₗ[R] Hr R K i := (cl _ _).comp u
  let g : W (R := R) K i →ₗ[R] HQ R K (i+1) := (cl _ _).comp v
  -- surjective, because a cycle of `K` is a boundary in `F`
  have fs : Function.Surjective f := by
    refine cl_onto.comp fun z => ?_
    obtain ⟨y, hy, e⟩ := cone (into K i z.val.property) (congrArg Subtype.val z.property)
    exact ⟨⟨⟨y, hy⟩, by change d R y ∈ Cr R K i; rw [e]; exact z.val.property⟩,
      Subtype.ext (Subtype.ext e)⟩
  have gs : Function.Surjective g := by
    refine cl_onto.comp fun z => ?_
    obtain ⟨c, hc⟩ := Submodule.mkQ_surjective _ z.val
    refine ⟨⟨c, ?_⟩, Subtype.ext hc⟩
    have h : bdQ R K (sub_add_cancel (i+1) 1) z.val = 0 := z.property
    rw [← hc] at h
    have h := (Submodule.Quotient.mk_eq_zero _).mp h
    change d R c.val ∈ Cr R K (i+1-1) at h
    rwa [add_sub_cancel_right] at h
  -- injective: `c` represents 0 on both sides if it is a chain of `K` plus a boundary
  have fk : ∀ c, f c = 0 ↔ ∃ c' ∈ Cr R K (i+1), d R c' = d R c.val.val := by
    intro c
    refine cl_zero.trans ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      exact ⟨x.val, x.property, congrArg Subtype.val hx⟩
    · rintro ⟨x, hx, e⟩
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have gk : ∀ c, g c = 0 ↔ ∃ c' ∈ Cr R K (i+1), d R c' = d R c.val.val := by
    intro c
    refine cl_zero.trans ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      have h := (Submodule.Quotient.eq _).mp hx.symm
      change c.val.val - d R y.val ∈ Cr R K (i+1) at h
      exact ⟨_, h, by rw [map_sub, dd y.property, sub_zero]⟩
    · rintro ⟨x, hx, e⟩
      obtain ⟨y, hy, g⟩ := cone (Submodule.sub_mem _ c.val.property (into K _ hx))
        (by rw [map_sub, e, sub_self])
      refine ⟨Submodule.Quotient.mk ⟨y, hy⟩, ((Submodule.Quotient.eq _).mpr ?_).symm⟩
      change c.val.val - d R y ∈ Cr R K (i+1)
      rw [g, sub_sub_cancel]; exact hx
  exact sameKernel f g fs gs fun c => (fk c).trans (gk c).symm
end missing

section complements
variable [Fintype V] [LinearOrder V]

/-- The number of `j` if the elements of `V` are numbered from `1` to `n`. -/
def num (j : V) : ℕ := (univ.filter (· ≤ j)).card

variable (R) in
/-- `s(τ) = (-1)^{∑_{j ∈ τ} j}`. -/
def sgn (τ : Finset V) : R := (-1) ^ ∑ j ∈ τ, num j

lemma sgn_sq (τ : Finset V) : sgn R τ * sgn R τ = 1 := by
  rw [sgn, ← pow_add, ← two_mul, pow_mul]; simp

/-- `k + l = j - 1`. -/
lemma counts (τ : Finset V) (j : V) : below τ j + below τᶜ j + 1 = num j := by
  have e : univ.filter (· ≤ j) = insert j (τ.filter (· < j) ∪ τᶜ.filter (· < j)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union, mem_compl]
    rw [le_iff_eq_or_lt]; tauto
  rw [num, e, card_insert_of_notMem (by simp), card_union_of_disjoint]
  · rfl
  · rw [disjoint_left]; simp only [mem_filter, mem_compl]; tauto

/-- The rule for the signs: `s(τ \ {j}) (-1)^k = -(-1)^l s(τ)`. -/
lemma signs {τ : Finset V} {j : V} (h : j ∈ τ) :
    (-1 : R) ^ below τ j * sgn R (τ.erase j) = -(sgn R τ * (-1 : R) ^ below (τ.erase j)ᶜ j) := by
  have e : below (τ.erase j)ᶜ j = below τᶜ j := by
    unfold below; congr 1; ext x
    simp only [mem_filter, mem_compl, mem_erase]
    exact and_congr_left fun g => by simp [g.ne]
  have s : sgn R τ = (-1) ^ num j * sgn R (τ.erase j) := by
    rw [sgn, sgn, ← pow_add, add_sum_erase _ _ h]
  have q : (-1 : R) ^ below τᶜ j * (-1 : R) ^ below τᶜ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [e, s, ← counts τ j, pow_succ, pow_add]
  linear_combination (-(-1 : R) ^ below τ j * sgn R (τ.erase j)) * q

variable (R V) in
/-- `τ` goes to `s(τ)` times the cochain that is `1` on `V \ τ` and `0` on the other sets. -/
def Φ : E R V →ₗ[R] E R V →ₗ[R] R :=
  (basis R).constr R fun τ => sgn R τ • (basis R).coord τᶜ

lemma Φ_basis (τ : Finset V) (y : E R V) :
    Φ R V (basis R τ) y = sgn R τ * (basis R).repr y τᶜ := by
  rw [Φ, Module.Basis.constr_basis]; rfl

lemma Φ_apply (x : E R V) (σ : Finset V) :
    Φ R V x (basis R σ) = sgn R σᶜ * (basis R).repr x σᶜ := by
  refine LinearMap.congr_fun (f := (Φ R V).flip (basis R σ))
    (g := sgn R σᶜ • (basis R).coord σᶜ) ((basis R).ext fun τ => ?_) x
  change Φ R V (basis R τ) (basis R σ) = sgn R σᶜ * (basis R).repr (basis R τ) σᶜ
  rw [Φ_basis, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases h : σ = τᶜ
  · subst h; simp
  · rw [ite_eq_right fun e => h e.symm, ite_eq_right fun e => h (by rw [← e, compl_compl]),
      mul_zero, mul_zero]

/-- The maps `∂` and `δ` agree up to the factor `-1`. -/
lemma Φ_d (x y : E R V) : Φ R V (d R x) y = -Φ R V x (d R y) := by
  refine LinearMap.congr_fun₂ (f := (Φ R V).comp (d R)) (g := -(Φ R V).compl₂ (d R))
    ((basis R).ext fun τ => (basis R).ext fun σ => ?_) x y
  change Φ R V (d R (basis R τ)) (basis R σ) = -Φ R V (basis R τ) (d R (basis R σ))
  rw [Φ_apply, Φ_basis, d_basis, d_basis, map_sum, map_sum, sum_apply,
    sum_apply]
  simp only [map_smul, Module.Basis.repr_self, smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : ∃ j ∈ τ, σ = (τ.erase j)ᶜ
  · obtain ⟨j, hj, rfl⟩ := h
    have inj : ∀ i ∈ τ, τ.erase i = τ.erase j → i = j := fun i hi e => by
      by_contra n
      exact notMem_erase i τ (e ▸ mem_erase.mpr ⟨n, hi⟩)
    have e : (τ.erase j)ᶜ = insert j τᶜ := by rw [compl_erase]
    rw [compl_compl, sum_eq_single_of_mem j hj fun i hi n => ite_eq_right fun e => n (inj i hi e.symm),
      ite_eq_left rfl, sum_eq_single_of_mem j (by simp) fun i hi n => ite_eq_right fun g => ?_,
      ite_eq_left (by rw [e, erase_insert (by simpa using hj)]), mul_comm, signs hj]
    have : j ∈ ((τ.erase j)ᶜ).erase i := mem_erase.mpr ⟨n.symm, by simp⟩
    rw [← g] at this
    exact mem_compl.mp this hj
  · rw [sum_eq_zero fun j hj => ite_eq_right fun e => h ⟨j, hj, by rw [← e, compl_compl]⟩,
      sum_eq_zero fun j hj => ite_eq_right fun e => h ⟨j, ?_, ?_⟩]
    · simp
    · by_contra n
      exact notMem_erase j σ (e ▸ mem_compl.mpr n : j ∈ σ.erase j)
    · rw [compl_erase, e, insert_erase hj]

variable (K : Complex V) (h : univ ∉ K.faces)

variable (R) in
/-- The map `Φ` from `Q_i` to the cochains of `K^∨` of the degree `n - i - 2`. -/
def comparison {i j : ℤ} (e : i + j + 2 = Fintype.card V) :
    Q R K i ≃ₗ[R] (Cr R (dualComplex K h) j →ₗ[R] R) := by
  let f : Cr R (full V) i →ₗ[R] (Cr R (dualComplex K h) j →ₗ[R] R) :=
    ((Cr R (dualComplex K h) j).subtype.dualMap.comp (Φ R V)).comp (Cr R (full V) i).subtype
  have size (s : Finset V) : (sᶜ.card : ℤ) + s.card = Fintype.card V := by
    exact_mod_cast card_compl_add_card s
  have onto : Function.Surjective f := by
    intro g
    obtain ⟨G, hG⟩ : ∃ G : Finset V → R, ∀ σ (hσ : basis R σ ∈ Cr R (dualComplex K h) j),
        G σ = g ⟨_, hσ⟩ := by
      classical
      exact ⟨fun σ => if hσ : basis R σ ∈ Cr R (dualComplex K h) j then g ⟨_, hσ⟩ else 0,
        fun σ hσ => dite_eq_left hσ⟩
    let T := univ.filter fun τ : Finset V => (τ.card : ℤ) = i + 1
    let x : E R V := ∑ τ ∈ T, (sgn R τ * G τᶜ) • basis R τ
    have hx : x ∈ Cr R (full V) i := Submodule.sum_mem _ fun τ hτ =>
      Submodule.smul_mem _ _ (basis_Cr trivial (mem_filter.mp hτ).2)
    refine ⟨⟨x, hx⟩, ?_⟩
    ext y
    -- it is enough to compare the values on the sets of `K^∨`
    have sp : y.val ∈ Submodule.span R {z | ∃ σ ∈ (dualComplex K h).faces,
        (σ.card : ℤ) = j + 1 ∧ basis R σ = z} := by
      rw [← (basis R).sum_repr y.val]
      refine Submodule.sum_mem _ fun σ _ => ?_
      by_cases c : (basis R).repr y.val σ = 0
      · rw [c, zero_smul]; exact Submodule.zero_mem _
      · obtain ⟨a, b⟩ := mem_Cr.mp y.property σ c
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, a, b, rfl⟩)
    obtain ⟨y, hy⟩ := y
    change y ∈ _ at sp
    change Φ R V x y = g ⟨y, hy⟩
    have le : Submodule.span R {z | ∃ σ ∈ (dualComplex K h).faces,
        (σ.card : ℤ) = j + 1 ∧ basis R σ = z} ≤ Cr R (dualComplex K h) j :=
      Submodule.span_le.mpr fun _ ⟨σ, a, b, c⟩ => c ▸ basis_Cr a b
    induction sp using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨σ, a, b, rfl⟩ := hz
      have c := size σ
      have m : σᶜ ∈ T := mem_filter.mpr ⟨mem_univ _, by omega⟩
      rw [Φ_apply, map_sum, sum_apply, sum_eq_single_of_mem _ m fun τ _ n => ?_,
        map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
        mul_one, ← mul_assoc, sgn_sq, one_mul, compl_compl, hG]
      rw [map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne n.symm,
        smul_zero]
    | zero => rw [map_zero]; exact (map_zero g).symm
    | add a b ha hb u v =>
      rw [map_add, u (le ha), v (le hb)]; exact (map_add g _ _).symm
    | smul r a ha u =>
      rw [map_smul, u (le ha)]; exact (map_smul g r _).symm
  have ker : LinearMap.ker f = (Cr R K i).comap (Cr R (full V) i).subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_Cr]
    constructor
    · intro z s hs
      have m := (mem_Cr.mp x.property s hs).2
      refine ⟨?_, m⟩
      by_contra n
      have c := size s
      have l := LinearMap.congr_fun z ⟨basis R sᶜ, basis_Cr
        (show sᶜᶜ ∉ K.faces by rwa [compl_compl]) (by omega)⟩
      change Φ R V x.val (basis R sᶜ) = 0 at l
      rw [Φ_apply, compl_compl] at l
      apply hs
      rw [← one_mul ((basis R).repr x.val s), ← sgn_sq (R := R) s, mul_assoc, l, mul_zero]
    · intro z
      ext y
      change Φ R V x.val y.val = 0
      rw [← (basis R).sum_repr y.val, map_sum]
      refine sum_eq_zero fun σ _ => ?_
      rw [map_smul, Φ_apply]
      by_cases a : (basis R).repr y.val σ = 0
      · rw [a, zero_smul]
      by_cases b : (basis R).repr x.val σᶜ = 0
      · rw [b, mul_zero, smul_zero]
      exact ((mem_Cr.mp y.property σ a).1 (z _ b).1).elim
  exact (Submodule.quotEquivOfEq _ _ ker.symm).trans (f.quotKerEquivOfSurjective onto)

lemma comparison_mk {i j : ℤ} (e : i + j + 2 = Fintype.card V) (x : Cr R (full V) i)
    (y : Cr R (dualComplex K h) j) :
    comparison R K h e (Submodule.Quotient.mk x) y = Φ R V x.val y.val := rfl

/-- Step 2. `H_{i+1}(Q) ≅ H̃^{n-i-3}(K^∨)`. -/
def step2 {i j : ℤ} (e : j = Fintype.card V - i - 3) :
    HQ R K (i+1) ≃ₗ[R] HCr R (dualComplex K h) j := by
  refine agree (comparison R K h (by omega)) (comparison R K h (by omega))
    (comparison R K h (by omega)) ?_ ?_ <;>
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    ext y
    exact Φ_d x.val y.val
end complements

/-- top.cohomology.alexander.proof. For every finite set `V` and every complex `K` of proper subsets
of `V`, and for every integer `i`: `H̃_i(K) ≅ H̃^{n-i-3}(K^∨)`, over every commutative ring and in
particular over the integers. -/
theorem alexander {V : Type} [Fintype V] [DecidableEq V] (K : Complex V) (h : univ ∉ K.faces)
    (R : Type) [CommRing R] (i : ℤ) :
    Nonempty (Hr R K i ≃ₗ[R] HCr R (dualComplex K h) (Fintype.card V - i - 3)) := by
  classical
  obtain ⟨o, ho⟩ : ∃ o : LinearOrder V, o.toDecidableEq = ‹DecidableEq V› := by
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    exact ⟨LinearOrder.lift' e e.injective, Subsingleton.elim _ _⟩
  subst ho
  -- `∅ ∈ K` and `V ∉ K`, so `n ≥ 1`
  have : Nonempty V := by
    by_contra n
    rw [not_nonempty_iff] at n
    exact h (by rw [univ_eq_empty]; exact K.empty)
  exact ⟨(step1 K i).trans (step2 K h rfl)⟩

end Arche.Lessons.SimplicialCohomology.Alexander
