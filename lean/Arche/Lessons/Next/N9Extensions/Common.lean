import Arche.Lessons.Homological.Balance

/-! `mod.glue.common.proof`: the part that is lost in a tensor product, as common elements of two
submodules up to products. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.Common

open Function TensorProduct
open Arche.Lessons.Homological.SharedA Arche.Lessons.Homological.Lifting
open Arche.Lessons.ExactSequences.LongExact (homology boundaries)

universe u v v' w

variable {R : Type u} [CommRing R]

/-- A quotient of a part `S` by those of its elements that lie in `T`. -/
abbrev Modulo {V : Type*} [AddCommGroup V] [Module R V] (S T : Submodule R V) : Type _ :=
  S ⧸ T.comap S.subtype

/-! ### Step 1 -/

section Middle

variable {P₂ P₁ K P : Type*} [AddCommGroup P₂] [Module R P₂] [AddCommGroup P₁] [Module R P₁]
  [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]

/-- If `P₂ → P₁ → K → 0` is exact, then `K ⊗ N` is the cokernel of `P₂ ⊗ N → P₁ ⊗ N`. So the
homology of `P₂ ⊗ N → P₁ ⊗ N → P ⊗ N` at the middle is the kernel of `K ⊗ N → P ⊗ N`. -/
theorem middle (N : Type*) [AddCommGroup N] [Module R N] {d₂ : P₂ →ₗ[R] P₁} {e : P₁ →ₗ[R] K}
    {d₁ : P₁ →ₗ[R] P} {k : K →ₗ[R] P} (h : Exact d₂ e) (he : Surjective e) (hd : d₁ = k ∘ₗ e) :
    ∃ φ : homology (d₂.rTensor N) (d₁.rTensor N) ≃ₗ[R] (k.rTensor N).ker,
      ∀ x hx, (φ (cls _ _ x hx) : K ⊗[R] N) = e.rTensor N x := by
  have cok : Exact (d₂.rTensor N) (e.rTensor N) := rTensor_exact N h he
  have sur : Surjective (e.rTensor N) := LinearMap.rTensor_surjective N he
  have fac (x) : d₁.rTensor N x = k.rTensor N (e.rTensor N x) := by
    rw [hd, LinearMap.rTensor_comp, LinearMap.comp_apply]
  let ψ : (d₁.rTensor N).ker →ₗ[R] (k.rTensor N).ker :=
    (e.rTensor N).restrict fun x hx => (fac x).symm.trans hx
  have zero : boundaries (d₂.rTensor N) (d₁.rTensor N) ≤ ψ.ker := by
    rintro ⟨x, hx⟩ ⟨t, ht⟩
    exact Subtype.ext ((cok x).mpr ⟨t, ht⟩)
  refine ⟨LinearEquiv.ofBijective ((boundaries _ _).liftQ ψ zero) ⟨?_, ?_⟩, fun x hx => rfl⟩
  · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := exists_cls _ _ z
    exact (cls_eq_zero _ _).mpr ((cok x).mp (congrArg Subtype.val hz))
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := sur y
    exact ⟨cls _ _ x ((fac x).trans hy), rfl⟩

end Middle

/-- A resolution of the kernel of `p : P → M` is continued by `P` to a resolution of `M`. -/
def prolong {M : Type v'} [AddCommGroup M] [Module R M] {P : Type (max u v)} [AddCommGroup P]
    [Module R P] [Module.Projective R P] (p : P →ₗ[R] M) (hp : Surjective p) :
    Resolution.{u, v', max u v} R M :=
  let F := freeResolution.{u, v} R p.ker
  (LeftSequence.cons p hp ⟨F.X, F.d, F.ε, F.surj, F.exact₀, F.exact⟩).toResolution fun
    | 0 => inferInstanceAs (Module.Projective R P)
    | n + 1 => inferInstanceAs (Module.Projective R (F.X n))

/-- Every module has a resolution. -/
def resolve (M : Type v) [AddCommGroup M] [Module R M] : Resolution.{u, v, max u v} R M :=
  prolong.{u, v, v} (Finsupp.linearCombination R (id : M → M))
    (Finsupp.linearCombination_id_surjective R M)

/-- Step 1, part (a): one projective module is enough to compute `Tor_1(M,N)`. -/
theorem step1 {M : Type v'} [AddCommGroup M] [Module R M] {K : Type*} [AddCommGroup K] [Module R K]
    {P : Type (max u v)} [AddCommGroup P] [Module R P] [Module.Projective R P]
    {k : K →ₗ[R] P} {p : P →ₗ[R] M} (hk : Injective k) (kp : Exact k p) (hp : Surjective p)
    (N : Type*) [AddCommGroup N] [Module R N] (PM : Resolution R M) :
    Nonempty (Tor N PM 1 ≃ₗ[R] (k.rTensor N).ker) := by
  let F := freeResolution.{u, v} R p.ker
  -- the inclusion of the relations identifies `K` with the kernel of `p`
  let κ : K ≃ₗ[R] p.ker := LinearEquiv.ofBijective
    (k.codRestrict p.ker fun x => kp.apply_apply_eq_zero x)
    ⟨fun x y h => hk (congrArg Subtype.val h), fun ⟨y, hy⟩ =>
      ((kp y).mp hy).imp fun _ h => Subtype.ext h⟩
  let e : F.X 0 →ₗ[R] K := κ.symm.toLinearMap ∘ₗ F.ε
  have ex : Exact (F.d 0) e := fun x => by
    rw [← F.exact₀ x]
    exact κ.symm.map_eq_zero_iff
  have fac : p.ker.subtype ∘ₗ F.ε = k ∘ₗ e := LinearMap.ext fun x =>
    (congrArg Subtype.val (κ.apply_symm_apply (F.ε x))).symm
  obtain ⟨φ, -⟩ := middle N ex (κ.symm.surjective.comp F.surj) fac
  exact ⟨(torEquiv N PM (prolong.{u, v, v'} p hp) 1).trans φ⟩

/-! ### Step 2 -/

/-- Let `X → V` be injective, `Z` the quotient of `X` by the image of `T`, and `W` the quotient of
`V` by the image of `Y`. The class of `x` goes to `0` in `W` if and only if `x` lies in the image of
`Y`. So the kernel of `Z → W` consists of the common elements modulo the image of `T`. -/
theorem common_part {T X Y Z V W : Type*} [AddCommGroup T] [Module R T] [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W]
    {i : T →ₗ[R] X} {π : X →ₗ[R] Z} {a : X →ₗ[R] V} {b : Y →ₗ[R] V} {ρ : V →ₗ[R] W} {c : Z →ₗ[R] W}
    (ha : Injective a) (iπ : Exact i π) (hπ : Surjective π) (bρ : Exact b ρ)
    (sq : ∀ x, c (π x) = ρ (a x)) {S D : Submodule R V} (hS : S = a.range ⊓ b.range)
    (hD : D = (a ∘ₗ i).range) :
    ∃ E : Modulo S D ≃ₗ[R] c.ker,
      ∀ x (hx : a x ∈ S), (E (Submodule.Quotient.mk ⟨a x, hx⟩) : Z) = π x := by
  subst hS hD
  let α := LinearEquiv.ofInjective a ha
  have back (x) (h : a x ∈ a.range) : α.symm ⟨a x, h⟩ = x := α.symm_apply_apply x
  let θ : ↥(a.range ⊓ b.range) →ₗ[R] c.ker :=
    (π ∘ₗ α.symm.toLinearMap ∘ₗ Submodule.inclusion inf_le_left).codRestrict _ (by
      rintro ⟨_, ⟨x, rfl⟩, hb⟩
      exact (congrArg (fun t => c (π t)) (back x ⟨x, rfl⟩)).trans
        ((sq x).trans ((bρ _).mpr hb)))
  have rule (x) (hx : a x ∈ a.range ⊓ b.range) : (θ ⟨a x, hx⟩ : Z) = π x :=
    congrArg π (back x hx.1)
  have ker : θ.ker = (a ∘ₗ i).range.comap (a.range ⊓ b.range).subtype := by
    ext ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := hz.1
    have : θ ⟨a x, hz⟩ = 0 ↔ π x = 0 := by rw [← rule x hz, Submodule.coe_eq_zero]
    refine this.trans ((iπ x).trans ⟨?_, ?_⟩)
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, ha ht⟩
  have sur : Surjective θ := by
    rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := hπ z
    have hx : a x ∈ a.range ⊓ b.range := ⟨⟨x, rfl⟩, (bρ _).mp ((sq x).symm.trans hz)⟩
    exact ⟨⟨a x, hx⟩, Subtype.ext (rule x hx)⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ ker.symm).trans (θ.quotKerEquivOfSurjective sur),
    fun x hx => rule x hx⟩

section Sequences

variable {K P M L Q N : Type*} [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
  [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L] [AddCommGroup Q] [Module R Q]
  [AddCommGroup N] [Module R N]
  {k : K →ₗ[R] P} {p : P →ₗ[R] M} {l : L →ₗ[R] Q} {q : Q →ₗ[R] N}

/-- The common elements of `K ⊗ Q` and `P ⊗ L` in `P ⊗ Q`. -/
abbrev both (k : K →ₗ[R] P) (l : L →ₗ[R] Q) : Submodule R (P ⊗[R] Q) :=
  (k.rTensor Q).range ⊓ (l.lTensor P).range

/-- The image of `K ⊗ L` in `P ⊗ Q`. -/
abbrev products (k : K →ₗ[R] P) (l : L →ₗ[R] Q) : Submodule R (P ⊗[R] Q) :=
  (TensorProduct.map k l).range

/-- Step 2: the kernel of `K ⊗ N → P ⊗ N`. -/
theorem step2 [Module.Projective R Q] (hk : Injective k) (lq : Exact l q) (hq : Surjective q) :
    ∃ E : Modulo (both k l) (products k l) ≃ₗ[R] (k.rTensor N).ker,
      ∀ x (hx : k.rTensor Q x ∈ both k l),
        (E (Submodule.Quotient.mk ⟨_, hx⟩) : K ⊗[R] N) = q.lTensor K x :=
  common_part (Module.Flat.rTensor_preserves_injective_linearMap k hk) (lTensor_exact K lq hq)
    (LinearMap.lTensor_surjective K hq) (lTensor_exact P lq hq)
    (fun x => Homological.Balance.square k q x) rfl (by rw [LinearMap.rTensor_comp_lTensor])

/-- Step 2 for the exchanged sequences: the same expression is the kernel of `M ⊗ L → M ⊗ Q`. -/
theorem step2_exchanged [Module.Projective R P] (hl : Injective l) (kp : Exact k p)
    (hp : Surjective p) :
    ∃ E : Modulo (both k l) (products k l) ≃ₗ[R] (l.lTensor M).ker,
      ∀ x (hx : l.lTensor P x ∈ both k l),
        (E (Submodule.Quotient.mk ⟨_, hx⟩) : M ⊗[R] L) = p.rTensor L x :=
  common_part (Module.Flat.lTensor_preserves_injective_linearMap l hl) (rTensor_exact L kp hp)
    (LinearMap.rTensor_surjective L hp) (rTensor_exact Q kp hp)
    (fun x => (Homological.Balance.square p l x).symm) (inf_comm _ _)
    (by rw [LinearMap.lTensor_comp_rTensor])

end Sequences

/-- The symmetry `Tor_1(M,N) ≅ Tor_1(N,M)`, from two given sequences. -/
theorem symmetry_of {M : Type v} [AddCommGroup M] [Module R M] {N : Type v'} [AddCommGroup N]
    [Module R N] {K L : Type*} [AddCommGroup K] [Module R K] [AddCommGroup L] [Module R L]
    {P : Type (max u v)} [AddCommGroup P] [Module R P] [Module.Projective R P]
    {Q : Type (max u v')} [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    {k : K →ₗ[R] P} {p : P →ₗ[R] M} (hk : Injective k) (kp : Exact k p) (hp : Surjective p)
    {l : L →ₗ[R] Q} {q : Q →ₗ[R] N} (hl : Injective l) (lq : Exact l q) (hq : Surjective q)
    (PM : Resolution R M) (PN : Resolution R N) :
    Nonempty (Tor N PM 1 ≃ₗ[R] Tor M PN 1) := by
  obtain ⟨a⟩ := step1.{u, v, v} hk kp hp N PM
  obtain ⟨b, -⟩ := step2 (N := N) hk lq hq
  obtain ⟨c, -⟩ := step2_exchanged (M := M) hl kp hp
  obtain ⟨d⟩ := Homological.Balance.ker_comm l M
  obtain ⟨e⟩ := step1.{u, v', v'} hl lq hq M PN
  exact ⟨(((a.trans b.symm).trans c).trans d).trans e.symm⟩

/-- The symmetry `Tor_1(M,N) ≅ Tor_1(N,M)`, for all resolutions. -/
theorem symmetry {M : Type v} [AddCommGroup M] [Module R M] {N : Type v'} [AddCommGroup N]
    [Module R N] (PM : Resolution R M) (PN : Resolution R N) :
    Nonempty (Tor N PM 1 ≃ₗ[R] Tor M PN 1) := by
  have main {P : Type (max u v)} [AddCommGroup P] [Module R P] [Module.Projective R P]
      {Q : Type (max u v')} [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
      (p : P →ₗ[R] M) (hp : Surjective p) (q : Q →ₗ[R] N) (hq : Surjective q) :
      Nonempty (Tor N PM 1 ≃ₗ[R] Tor M PN 1) :=
    symmetry_of p.ker.injective_subtype (LinearMap.exact_subtype_ker_map p) hp
      q.ker.injective_subtype (LinearMap.exact_subtype_ker_map q) hq PM PN
  exact main _ (Finsupp.linearCombination_id_surjective R M) _
    (Finsupp.linearCombination_id_surjective R N)

/-! ### Step 3 -/

/-- An isomorphism carries `S` modulo `T` to the image of `S` modulo the image of `T`. -/
theorem modulo_congr {V V' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
    (e : V ≃ₗ[R] V') {S T : Submodule R V} {S' T' : Submodule R V'}
    (hS : ∀ x, e x ∈ S' ↔ x ∈ S) (hT : ∀ x, e x ∈ T' ↔ x ∈ T) :
    Nonempty (Modulo S T ≃ₗ[R] Modulo S' T') := by
  have hS' : S.map e.toLinearMap = S' := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hS]
    exact ⟨fun ⟨z, hz, h⟩ => e.injective h ▸ hz, fun h => ⟨x, h, rfl⟩⟩
  let f : S ≃ₗ[R] S' := e.ofSubmodules S S' hS'
  refine ⟨Submodule.Quotient.equiv _ _ f ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  exact ⟨fun ⟨z, hz, h⟩ => (hT x).mpr (f.injective h ▸ hz), fun h => ⟨x, (hT x).mp h, rfl⟩⟩

section Ideals

variable (I J : Ideal R)

/-- In `R ⊗ R = R` the submodule `I ⊗ R` is `I`. -/
theorem left_ideal (x : R ⊗[R] R) :
    TensorProduct.lid R R x ∈ I ↔ x ∈ (I.subtype.rTensor R).range := by
  constructor
  · intro h
    refine ⟨⟨_, h⟩ ⊗ₜ 1, (TensorProduct.lid R R).injective ?_⟩
    simp
  · rintro ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | tmul a r => simpa using I.mul_mem_right r a.2
    | add y z hy hz => rw [map_add, map_add]; exact I.add_mem hy hz

/-- In `R ⊗ R = R` the submodule `R ⊗ J` is `J`. -/
theorem right_ideal (x : R ⊗[R] R) :
    TensorProduct.lid R R x ∈ J ↔ x ∈ (J.subtype.lTensor R).range := by
  constructor
  · intro h
    refine ⟨1 ⊗ₜ ⟨_, h⟩, (TensorProduct.lid R R).injective ?_⟩
    simp
  · rintro ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | tmul r a => simpa using J.mul_mem_left r a.2
    | add y z hy hz => rw [map_add, map_add]; exact J.add_mem hy hz

/-- In `R ⊗ R = R` the image of `I ⊗ J` is `IJ`. -/
theorem product_ideal (x : R ⊗[R] R) :
    TensorProduct.lid R R x ∈ I * J ↔ x ∈ products I.subtype J.subtype := by
  constructor
  · intro h
    have : I * J ≤ (products I.subtype J.subtype).map (TensorProduct.lid R R).toLinearMap :=
      Ideal.mul_le.mpr fun a ha b hb => ⟨a ⊗ₜ b, ⟨⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩, rfl⟩, by simp⟩
    obtain ⟨y, hy, e⟩ := this h
    exact (TensorProduct.lid R R).injective e ▸ hy
  · rintro ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | tmul a b => simpa using Ideal.mul_mem_mul a.2 b.2
    | add y z hy hz => rw [map_add, map_add]; exact (I * J).add_mem hy hz

/-- Step 3, part (c): `Tor_1(R/I,R/J) ≅ (I ∩ J)/IJ`. -/
theorem step3 (PM : Resolution R (R ⧸ I)) :
    Nonempty (Tor (R ⧸ J) PM 1 ≃ₗ[R] Modulo (I ⊓ J) (I * J)) := by
  have kp : Exact I.subtype I.mkQ := LinearMap.exact_subtype_mkQ I
  have lq : Exact J.subtype J.mkQ := LinearMap.exact_subtype_mkQ J
  obtain ⟨a⟩ := step1.{u, u, u} I.injective_subtype kp I.mkQ_surjective (R ⧸ J) PM
  obtain ⟨b, -⟩ := step2 (N := R ⧸ J) I.injective_subtype lq J.mkQ_surjective
  obtain ⟨c⟩ := modulo_congr (TensorProduct.lid R R) (S := both I.subtype J.subtype)
    (S' := I ⊓ J) (fun x => and_congr (left_ideal I x) (right_ideal J x)) (product_ideal I J)
  exact ⟨(a.trans b.symm).trans c⟩

/-- Part (c) without the action of the ring. -/
theorem step3_add (PM : Resolution R (R ⧸ I)) :
    Nonempty (Tor (R ⧸ J) PM 1 ≃+ Modulo (I ⊓ J) (I * J)) :=
  (step3 I J PM).map LinearEquiv.toAddEquiv

end Ideals

/-- The example: the common multiples of `m` and `n` are the multiples of `mn/g`, and modulo `mn`
there are `g` classes. -/
theorem integers {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ z : ℤ, z ∈ Ideal.span {(m : ℤ)} ⊓ Ideal.span {(n : ℤ)} ↔ ((m * n / m.gcd n : ℕ) : ℤ) ∣ z) ∧
    Ideal.span {(m : ℤ)} * Ideal.span {(n : ℤ)} = Ideal.span {(m * n : ℤ)} ∧
    Nat.card (Modulo (Ideal.span {(m : ℤ)} ⊓ Ideal.span {(n : ℤ)})
      (Ideal.span {(m : ℤ)} * Ideal.span {(n : ℤ)})) = m.gcd n := by
  have multiples (z : ℤ) : z ∈ Ideal.span {(m : ℤ)} ⊓ Ideal.span {(n : ℤ)} ↔
      ((m * n / m.gcd n : ℕ) : ℤ) ∣ z := by
    rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    change _ ↔ ((m.lcm n : ℕ) : ℤ) ∣ z
    rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]
  have prod : Ideal.span {(m : ℤ)} * Ideal.span {(n : ℤ)} = Ideal.span {(m * n : ℤ)} :=
    Ideal.span_singleton_mul_span_singleton _ _
  refine ⟨multiples, prod, ?_⟩
  set c : ℕ := m * n / m.gcd n
  set S := Ideal.span {(m : ℤ)} ⊓ Ideal.span {(n : ℤ)}
  have cg : c * m.gcd n = m * n := Nat.div_mul_cancel ((Nat.gcd_dvd_left m n).mul_right n)
  have c0 : (c : ℤ) ≠ 0 := by
    intro h
    have : c = 0 := by exact_mod_cast h
    rw [this, zero_mul] at cg
    exact absurd cg.symm (Nat.mul_pos hm hn).ne'
  -- send `z` to the class of `cz`
  let f : ℤ →ₗ[ℤ] S := (LinearMap.toSpanSingleton ℤ S ⟨(c : ℤ), (multiples _).mpr dvd_rfl⟩)
  have hf (z : ℤ) : (f z : ℤ) = z * c := rfl
  let D : Submodule ℤ S := Submodule.comap S.subtype (Ideal.span {(m : ℤ)} * Ideal.span {(n : ℤ)})
  let F := D.mkQ ∘ₗ f
  have sur : Surjective F := (Submodule.mkQ_surjective _).comp fun ⟨y, hy⟩ => by
    obtain ⟨z, hz⟩ := (multiples y).mp hy
    exact ⟨z, Subtype.ext ((hf z).trans ((mul_comm _ _).trans hz.symm))⟩
  have ker : F.ker = Ideal.span {((m.gcd n : ℕ) : ℤ)} := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, prod, Submodule.subtype_apply, hf, Ideal.mem_span_singleton,
      Ideal.mem_span_singleton, show (m * n : ℤ) = (m.gcd n : ℕ) * c by
        rw [mul_comm (_ : ℤ) (c : ℤ)]; exact_mod_cast cg.symm]
    exact mul_dvd_mul_iff_right c0
  rw [← Nat.card_congr (F.quotKerEquivOfSurjective sur).toEquiv, ker,
    Nat.card_congr (Int.quotientSpanNatEquivZMod (m.gcd n)).toEquiv, Nat.card_zmod]

/-- `mod.glue.common.proof`. The statement has the parts of the prose in their order: the two maps
into `P ⊗ Q` are injective; (a); (b) with the rule for the isomorphism, then the exchanged kernel and
the symmetry; (c); the example. `Tor` is computed by an arbitrary projective resolution. -/
theorem common {M : Type v} [AddCommGroup M] [Module R M] {N : Type v'} [AddCommGroup N]
    [Module R N] {K L : Type*} [AddCommGroup K] [Module R K] [AddCommGroup L] [Module R L]
    {P : Type (max u v)} [AddCommGroup P] [Module R P] [Module.Projective R P]
    {Q : Type (max u v')} [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    {k : K →ₗ[R] P} {p : P →ₗ[R] M} (hk : Injective k) (kp : Exact k p) (hp : Surjective p)
    {l : L →ₗ[R] Q} {q : Q →ₗ[R] N} (hl : Injective l) (lq : Exact l q) (hq : Surjective q) :
    (Injective (k.rTensor Q) ∧ Injective (l.lTensor P)) ∧
    (∀ PM : Resolution.{u, v, w} R M, Nonempty (Tor N PM 1 ≃ₗ[R] (k.rTensor N).ker)) ∧
    ((∃ E : Modulo (both k l) (products k l) ≃ₗ[R] (k.rTensor N).ker,
        ∀ x (hx : k.rTensor Q x ∈ both k l),
          (E (Submodule.Quotient.mk ⟨_, hx⟩) : K ⊗[R] N) = q.lTensor K x) ∧
      Nonempty ((k.rTensor N).ker ≃ₗ[R] (l.lTensor M).ker) ∧
      ∀ (PM : Resolution.{u, v, w} R M) (PN : Resolution.{u, v', w} R N),
        Nonempty (Tor N PM 1 ≃ₗ[R] Tor M PN 1)) ∧
    (∀ (I J : Ideal R) (PI : Resolution.{u, u, w} R (R ⧸ I)),
      Nonempty (Tor (R ⧸ J) PI 1 ≃ₗ[R] Modulo (I ⊓ J) (I * J))) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      ∀ PZ : Resolution.{0, 0, w} ℤ (ℤ ⧸ Ideal.span {(m : ℤ)}),
        Nonempty (Tor (ℤ ⧸ Ideal.span {(n : ℤ)}) PZ 1 ≃+
          Modulo (Ideal.span {(m : ℤ)} ⊓ Ideal.span {(n : ℤ)}) (Ideal.span {(m * n : ℤ)})) ∧
        (∀ z : ℤ, z ∈ Ideal.span {(m : ℤ)} ⊓ Ideal.span {(n : ℤ)} ↔
          ((m * n / m.gcd n : ℕ) : ℤ) ∣ z) ∧
        Nat.card (Tor (ℤ ⧸ Ideal.span {(n : ℤ)}) PZ 1) = m.gcd n) := by
  refine ⟨⟨Module.Flat.rTensor_preserves_injective_linearMap k hk,
    Module.Flat.lTensor_preserves_injective_linearMap l hl⟩,
    fun PM => step1.{u, v, v} hk kp hp N PM, ⟨step2 hk lq hq, ?_, fun PM PN => ?_⟩,
    fun I J PI => step3 I J PI, fun m n hm hn PZ => ?_⟩
  · obtain ⟨b, -⟩ := step2 (N := N) hk lq hq
    obtain ⟨c, -⟩ := step2_exchanged (M := M) hl kp hp
    exact ⟨b.symm.trans c⟩
  · exact symmetry_of hk kp hp hl lq hq PM PN
  · obtain ⟨h₁, h₂, h₃⟩ := integers hm hn
    obtain ⟨E⟩ := step3_add (Ideal.span {(m : ℤ)}) (Ideal.span {(n : ℤ)}) PZ
    exact ⟨h₂ ▸ ⟨E⟩, h₁, (Nat.card_congr E.toEquiv).trans h₃⟩

end Arche.Lessons.Next.N9Extensions.Common
