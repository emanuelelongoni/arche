import Mathlib

namespace Arche.Lessons.Products.CentraliserAsWreath

open Equiv Function

noncomputable section

/-- grp.products.centraliser-as-wreath. Natural action on the c indices, including m = 1. -/
@[ext] structure Wreath (m c : ℕ) where
  f : Fin c → ZMod m
  π : Perm (Fin c)

variable {m k : ℕ}

/-- grp.products.centraliser-as-wreath. Pull back the second function by the inverse shuffle. -/
instance : Group (Wreath m k) where
  one := ⟨0, 1⟩
  mul x y := ⟨fun i => x.f i + y.f (x.π.symm i), x.π * y.π⟩
  inv x := ⟨fun i => -x.f (x.π i), x.π⁻¹⟩
  mul_assoc x y z := by
    apply Wreath.ext
    · funext i
      exact add_assoc _ _ _
    · exact mul_assoc _ _ _
  one_mul x := by
    apply Wreath.ext
    · funext i
      exact zero_add _
    · exact one_mul _
  mul_one x := by
    apply Wreath.ext
    · funext i
      exact add_zero _
    · exact mul_one _
  inv_mul_cancel x := by
    apply Wreath.ext
    · funext i
      exact neg_add_cancel _
    · exact inv_mul_cancel _

variable {M : Type} (l c : M → ℕ)

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. coordinates: the model starts with the triples. -/
abbrev Point := Σ a : M, Fin (c a) × ZMod (l a)

/-- grp.products.centraliser-as-wreath. The product over the distinct lengths. -/
abbrev Data := ∀ a, Wreath (l a) (c a)

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. coordinates: advance one place. -/
def tau : Perm (Point l c) where
  toFun x := ⟨x.1, x.2.1, x.2.2 + 1⟩
  invFun x := ⟨x.1, x.2.1, x.2.2 - 1⟩
  left_inv := by rintro ⟨a,i,t⟩; simp
  right_inv := by rintro ⟨a,i,t⟩; simp

/-- grp.products.centraliser-as-wreath. Target group. -/
abbrev Central := Subgroup.centralizer ({tau l c} : Set (Perm (Point l c)))

variable {l c}

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. well-defined: subtract at the destination before undoing π. -/
def act (g : Data l c) : Perm (Point l c) where
  toFun x := ⟨x.1, (g x.1).π x.2.1, x.2.2 + (g x.1).f ((g x.1).π x.2.1)⟩
  invFun x := ⟨x.1, (g x.1).π.symm x.2.1, x.2.2 - (g x.1).f x.2.1⟩
  left_inv := by rintro ⟨a,i,t⟩; simp
  right_inv := by rintro ⟨a,i,t⟩; simp

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. well-defined: rotation commutes with adding one. -/
theorem wellDefined (g : Data l c) : act g ∈ Central l c := by
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  unfold Commute SemiconjBy
  ext ⟨a,i,t⟩ : 1
  simp [act, tau]
  exact add_right_comm _ _ _

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. homomorphism: the inverse in the twist cancels the last shuffle. -/
def phi : Data l c →* Central l c where
  toFun g := ⟨act g, wellDefined g⟩
  map_one' := by
    apply Subtype.ext
    apply Perm.ext
    rintro ⟨a,i,t⟩
    change (⟨a,i,t + 0⟩ : Point l c) = ⟨a,i,t⟩
    rw [add_zero]
  map_mul' g h := by
    apply Subtype.ext
    apply Perm.ext
    rintro ⟨a,i,t⟩
    let j := (h a).π i
    change (⟨a,(g a).π j,t + ((g a).f ((g a).π j) +
      (h a).f ((g a).π.symm ((g a).π j)))⟩ : Point l c) =
      ⟨a,(g a).π j,t + (h a).f j + (g a).f ((g a).π j)⟩
    rw [symm_apply_apply, add_comm ((g a).f _), add_assoc]

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. injective: the kernel fixes every base point. -/
theorem injective : Injective (phi (l := l) (c := c)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g h
  funext a
  have base (i : Fin (c a)) : (g a).π i = i ∧ (g a).f i = 0 := by
    have e := DFunLike.congr_fun (congrArg Subtype.val h) (⟨a,i,0⟩ : Point l c)
    change (⟨a,(g a).π i,0 + (g a).f ((g a).π i)⟩ : Point l c) = ⟨a,i,0⟩ at e
    simp at e
    exact ⟨e.1, by rw [← e.1]; exact e.2⟩
  exact Wreath.ext (funext fun i => (base i).2) (Perm.ext fun i => (base i).1)

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. surjective: positive powers visit every entry, including zero. -/
theorem advance (a : M) (i : Fin (c a)) (s : ZMod (l a)) (n : ℕ) :
    (tau l c ^ n) ⟨a,i,s⟩ = ⟨a,i,s + n⟩ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, ih]; simp [tau, add_assoc]

section
variable [∀ a, NeZero (l a)]

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. surjective: transport the whole orbit, recover π, then f. -/
theorem surjective (distinct : Injective l) :
    Surjective (phi (l := l) (c := c)) := by
  intro σ
  have comm := Subgroup.mem_centralizer_singleton_iff.mp σ.property
  have powers (z : ℤ) := comm.zpow_right z
  have move (a : M) (i : Fin (c a)) (n : ℕ) :
      σ.val ⟨a,i,(n : ZMod (l a))⟩ = (tau l c ^ n) (σ.val ⟨a,i,0⟩) := by
    have h := (powers n).eq
    rw [zpow_natCast] at h
    simpa only [Perm.mul_apply, advance, zero_add] using
      DFunLike.congr_fun h (⟨a,i,0⟩ : Point l c)
  let entry (a : M) (i : Fin (c a)) (t : ZMod (l a)) : Point l c := ⟨a,i,t⟩
  have emb (a : M) (i : Fin (c a)) : Injective (entry a i) := by
    intro x y h
    simpa [entry] using h
  -- The image is the entire target cycle. Count only those two cycles.
  have orbit (a : M) (i : Fin (c a)) :
      ∃ j : Fin (c a), ∃ s : ZMod (l a), σ.val (entry a i 0) = entry a j s ∧
        Set.range (σ.val ∘ entry a i) = Set.range (entry a j) := by
    obtain ⟨b,j,s,h⟩ : ∃ b, ∃ j, ∃ s, σ.val (entry a i 0) = entry b j s := by
      obtain ⟨b,j,s⟩ := σ.val (entry a i 0)
      exact ⟨b,j,s,rfl⟩
    have run (n : ℕ) : σ.val (entry a i n) = entry b j (s + n) := by
      unfold entry at *
      rw [move, h, advance]
    have onto : Set.range (σ.val ∘ entry a i) = Set.range (entry b j) := by
      ext x
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨s + t.val, by simpa using (run t.val).symm⟩
      · rintro ⟨t,rfl⟩
        exact ⟨((t-s).val : ZMod (l a)), by
          rw [comp_apply, run, ZMod.natCast_zmod_val, add_sub_cancel]⟩
    have size := congrArg Nat.card (congrArg (fun U : Set (Point l c) => ↥U) onto)
    rw [Nat.card_range_of_injective (σ.val.injective.comp (emb a i)),
        Nat.card_range_of_injective (emb b j)] at size
    have ab : a = b := distinct (by simpa [Nat.card_eq_fintype_card, ZMod.card] using size)
    subst b
    exact ⟨j,s,h,onto⟩
  choose p s hp using orbit
  have inj (a : M) : Injective (p a) := by
    intro i k eq
    have hit : entry a (p a i) (s a i) ∈ Set.range (σ.val ∘ entry a k) := by
      rw [(hp a k).2, ← eq]
      exact Set.mem_range_self _
    obtain ⟨t, ht⟩ := hit
    have same := σ.val.injective (ht.trans (hp a i).1.symm)
    simp [entry] at same
    exact same.1.symm
  let π (a : M) := Equiv.ofBijective (p a) (Finite.injective_iff_bijective.mp (inj a))
  let f (a : M) (j : Fin (c a)) := s a ((π a).symm j)
  refine ⟨fun a => ⟨f a, π a⟩, Subtype.ext (Perm.ext ?_)⟩
  rintro ⟨a,i,t⟩
  change entry a (π a i) (t + f a (π a i)) = σ.val (entry a i t)
  have base : σ.val ⟨a,i,0⟩ = ⟨a,π a i,s a i⟩ := (hp a i).1
  have e := move a i t.val
  rw [base, advance, ZMod.natCast_zmod_val, add_comm] at e
  unfold f
  rw [symm_apply_apply]
  exact e.symm

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. The isomorphism assembled from Steps 2–5. -/
def iso (distinct : Injective l) : Data l c ≃* Central l c :=
  MulEquiv.ofBijective phi ⟨injective, surjective distinct⟩

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. order: count pairs in each factor via the bijection. -/
theorem order [Fintype M] (distinct : Injective l) :
    Nat.card (Central l c) = ∏ a, l a ^ c a * (c a).factorial := by
  rw [← Nat.card_congr (iso (c := c) distinct).toEquiv, Nat.card_pi]
  apply Finset.prod_congr rfl
  intro a _
  let pair : Wreath (l a) (c a) ≃ ((Fin (c a) → ZMod (l a)) × Perm (Fin (c a))) :=
    ⟨fun x => (x.f,x.π), fun x => ⟨x.1,x.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr pair]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm, ZMod.card]

end

/-- grp.products.centraliser-as-wreath. One label per cycle. -/
abbrev Label (c : M → ℕ) := Σ a, Fin (c a)

/-- grp.products.centraliser-as-wreath. One additive offset per label. -/
abbrev Offset (l c : M → ℕ) := ∀ x : Label c, ZMod (l x.1)

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. two-subgroups: independent translations commute by addition. -/
def rotate : Multiplicative (Offset l c) →* Perm (Point l c) where
  toFun f := act (fun a => ⟨fun i => f.toAdd ⟨a,i⟩, 1⟩)
  map_one' := by
    apply Perm.ext
    rintro ⟨a,i,t⟩
    change (⟨a,i,t + 0⟩ : Point l c) = ⟨a,i,t⟩
    rw [add_zero]
  map_mul' f h := by
    apply Perm.ext
    rintro ⟨a,i,t⟩
    change (⟨a,i,t + (f.toAdd ⟨a,i⟩ + h.toAdd ⟨a,i⟩)⟩ : Point l c) =
      ⟨a,i,t + h.toAdd ⟨a,i⟩ + f.toAdd ⟨a,i⟩⟩
    rw [add_comm (f.toAdd _), add_assoc]

open Classical in
/-- grp.products.centraliser-as-wreath. One cycle adds one at its label and zero elsewhere. -/
def cycle (l : M → ℕ) (x : Label c) : Perm (Point l c) :=
  rotate (Multiplicative.ofAdd (Pi.single x 1 : Offset l c))

variable [∀ a, NeZero (l a)] [Fintype M]

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. two-subgroups: every offset is a sum of single-cycle offsets,
each of which yields the corresponding power of a cycle. -/
theorem rotations :
    (rotate (l := l) (c := c)).range = Subgroup.closure (Set.range (cycle (c := c) l)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    let f := g.toAdd
    let part (x : Label c) : Offset l c := Pi.single x (f x)
    have decomp : (∑ x, part x) = f := by
      funext i
      rw [Finset.sum_apply]
      exact Fintype.sum_pi_single i f
    let R := Subgroup.closure (Set.range (cycle (c := c) l))
    have single (x : Label c) : rotate (Multiplicative.ofAdd (part x)) ∈ R := by
      have pow : (Multiplicative.ofAdd (Pi.single x 1 : Offset l c)) ^ (f x).val =
          Multiplicative.ofAdd (part x) := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow]
        funext y
        by_cases h : y = x
        · subst y
          simp [part, nsmul_eq_mul]
        · simp [part, Pi.single_eq_of_ne h]
      rw [← pow, map_pow]
      exact R.pow_mem (Subgroup.subset_closure (Set.mem_range_self (f := cycle l) x)) _
    have partialSum (s : Finset (Label c)) :
        rotate (Multiplicative.ofAdd (∑ x ∈ s, part x)) ∈ R := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, ofAdd_zero, map_one]; exact R.one_mem
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, ofAdd_add, map_mul]
        exact R.mul_mem (single x) ih
    have result := partialSum Finset.univ
    rw [decomp] at result
    exact result
  · rw [Subgroup.closure_le]
    rintro _ ⟨x,rfl⟩
    exact ⟨Multiplicative.ofAdd (Pi.single x 1 : Offset l c), rfl⟩

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. two-subgroups: identify both images in the ambient permutation group. -/
theorem twoSubgroups (g : Data l c) :
    ((∀ a, (g a).π = 1) ↔ act g ∈ Subgroup.closure (Set.range (cycle (c := c) l))) ∧
    ((∀ a, (g a).f = 0) ↔ ∃ p : ∀ a, Perm (Fin (c a)),
      ∀ a i t, act g ⟨a,i,t⟩ = ⟨a,p a i,t⟩) := by
  rw [← rotations]
  constructor
  · constructor
    · intro h
      refine ⟨Multiplicative.ofAdd (fun x : Label c => (g x.1).f x.2 : Offset l c), ?_⟩
      change act (l := l) (c := c) (fun a => ⟨(g a).f, 1⟩) = act g
      apply congrArg act
      funext a
      exact Wreath.ext rfl (h a).symm
    · rintro ⟨f,h⟩ a
      apply Perm.ext
      intro i
      have eq := DFunLike.congr_fun h (⟨a,i,0⟩ : Point l c)
      change (⟨a,i,0 + f.toAdd ⟨a,i⟩⟩ : Point l c) =
        ⟨a,(g a).π i,0 + (g a).f ((g a).π i)⟩ at eq
      simp at eq
      exact eq.1.symm
  · constructor
    · intro h
      refine ⟨fun a => (g a).π, ?_⟩
      intro a i t
      simp [act, h]
    · rintro ⟨p,h⟩ a
      funext j
      have eq := h a ((g a).π.symm j) 0
      simp [act] at eq
      exact eq.2

/-- grp.products.centraliser-as-wreath. The three conclusions in coordinates, with the pointwise formula. -/
def Conclusions (l c : M → ℕ) : Prop :=
  ∃ Φ : Data l c ≃* Central l c,
    (∀ g a i t, (Φ g).val ⟨a,i,t⟩ =
      ⟨a,(g a).π i,t + (g a).f ((g a).π i)⟩) ∧
    Nat.card (Central l c) = (∏ a, l a ^ c a * (c a).factorial) ∧
    ∀ g, ((∀ a, (g a).π = 1) ↔ (Φ g).val ∈ Subgroup.closure (Set.range (cycle (c := c) l))) ∧
      ((∀ a, (g a).f = 0) ↔ ∃ p : ∀ a, Perm (Fin (c a)),
        ∀ a i t, (Φ g).val ⟨a,i,t⟩ = ⟨a,p a i,t⟩)

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them. Starting in coordinates, use the explicit inverse, product
calculation, kernel and orbit argument, then count and identify the two subgroups. -/
theorem permuteCyclesAndRotateThem (distinct : Injective l) : Conclusions l c :=
  ⟨iso distinct, fun _ _ _ _ => rfl, order distinct, twoSubgroups⟩

/-- grp.products.centraliser-as-wreath. For distinct positive lengths in the coordinate model. -/
theorem centraliserAsWreath (distinct : Injective l) : Conclusions l c :=
  permuteCyclesAndRotateThem distinct

end

end Arche.Lessons.Products.CentraliserAsWreath

namespace Arche.Lessons.Products.CentraliserAsWreath

open Equiv Function MulAction Subgroup
noncomputable section

variable {α : Type} (τ : Perm α)

/-- Orbits include the singleton of each fixed point. Choose the quotient representative. -/
abbrev Orbits := orbitRel.Quotient (zpowers τ) α

def period (q : Orbits τ) := minimalPeriod (τ • ·) q.out

abbrev Lengths := Set.range (period τ)

def lengthOf (q : Orbits τ) : Lengths τ := ⟨period τ q, q, rfl⟩

def multiplicity (a : Lengths τ) := Nat.card {q : Orbits τ // lengthOf τ q = a}

variable [Fintype α]

instance (a : Lengths τ) : NeZero a.val := by
  obtain ⟨_, q, rfl⟩ := a
  exact MulAction.minimalPeriod_pos τ q.out

theorem multiplicity_pos (a : Lengths τ) : 0 < multiplicity τ a := by
  obtain ⟨_, q, rfl⟩ := a
  exact Nat.card_pos_iff.mpr ⟨⟨⟨q, rfl⟩⟩, inferInstance⟩

private def orbitChart : α ≃ Σ q : Orbits τ, ZMod (period τ q) :=
  (selfEquivSigmaOrbits (zpowers τ) α).trans
    (sigmaCongrRight fun q => orbitZPowersEquiv τ q.out)

omit [Fintype α] in
private theorem orbitChart_read (q : Orbits τ) (t : ℤ) :
    (orbitChart τ).symm ⟨q,t⟩ = (τ ^ t) q.out := by
  change (τ ^ (ZMod.cast (t : ZMod (period τ q)) : ℤ)) • q.out = (τ ^ t) • q.out
  rw [ZMod.coe_intCast, period, zpow_smul_mod_minimalPeriod]

private theorem numbered :
    ∃ pack : Point (M := Lengths τ) Subtype.val (multiplicity τ) ≃ α,
    ∃ base : ∀ a, Fin (multiplicity τ a) → α,
    ∀ a i (t : ℤ), pack ⟨a,i,t⟩ = (τ ^ t) (base a i) := by
  classical
  let num : Label (multiplicity τ) ≃ Orbits τ :=
    (sigmaCongrRight fun a => (Finite.equivFin {q // lengthOf τ q = a}).symm).trans
      (sigmaFiberEquiv (lengthOf τ))
  have size (a : Lengths τ) (i : Fin (multiplicity τ a)) :
      a.val = period τ (num ⟨a,i⟩) :=
    congrArg Subtype.val ((Finite.equivFin {q // lengthOf τ q = a}).symm i).property.symm
  let pack : Point (M := Lengths τ) Subtype.val (multiplicity τ) ≃ α :=
    (sigmaCongrRight fun a => (sigmaEquivProd (Fin (multiplicity τ a)) (ZMod a.val)).symm).trans <|
    (sigmaAssoc (fun a (_ : Fin (multiplicity τ a)) => ZMod a.val)).symm.trans <|
    (sigmaCongrRight fun (x : Label (multiplicity τ)) => (ZMod.ringEquivCongr (size x.1 x.2)).toEquiv).trans <|
    (sigmaCongrLeft (β := fun q => ZMod (period τ q)) num).trans (orbitChart τ).symm
  refine ⟨pack, fun a i => (num ⟨a,i⟩).out, ?_⟩
  intro a i t
  change (orbitChart τ).symm ⟨num ⟨a,i⟩, ZMod.ringEquivCongr (size a i) (t : ZMod a.val)⟩ = _
  rw [map_intCast, orbitChart_read]

/-- Step 1. Number each fibre of the length map and read positions as powers
of τ. The inverse formula for every integer includes independence of its lift. -/
theorem coordinates :
    ∃ e : α ≃ Point (M := Lengths τ) Subtype.val (multiplicity τ),
      (∀ x, e (τ x) = tau _ _ (e x)) ∧
      ∀ a i (t : ℤ), e.symm ⟨a,i,t⟩ = (τ ^ t) (e.symm ⟨a,i,0⟩) := by
  obtain ⟨pack,base,formula⟩ := numbered τ
  refine ⟨pack.symm, ?_, ?_⟩
  · intro x
    obtain ⟨⟨a,i,s⟩, rfl⟩ := pack.surjective x
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective s
    rw [symm_apply_apply, symm_apply_eq]
    change τ (pack ⟨a,i,t⟩) = pack ⟨a,i,(t : ZMod a.val) + 1⟩
    rw [← Int.cast_one (R := ZMod a.val), ← Int.cast_add, formula, formula, add_comm t, zpow_add, zpow_one]
    rfl
  · intro a i t
    change pack ⟨a,i,t⟩ = (τ ^ t) (pack ⟨a,i,0⟩)
    have zero : pack ⟨a,i,0⟩ = base a i := by simpa using formula a i 0
    rw [zero, formula]

section Transport

variable {M : Type} {l c : M → ℕ} (e : α ≃ Point l c)
  (step : ∀ x, e (τ x) = tau l c (e x))
omit [Fintype α] in
include step in
private theorem centralMap :
    (Central l c).map e.symm.permCongrHom.toMonoidHom = centralizer ({τ} : Set (Perm α)) := by
  let E := e.symm.permCongrHom
  have ht : E (tau l c) = τ := by
    ext x : 1
    exact e.symm_apply_eq.mpr (step x).symm
  apply SetLike.ext
  intro σ
  obtain ⟨g,rfl⟩ := E.surjective σ
  rw [mem_map_equiv, show e.symm.permCongrHom.symm (E g) = g from E.symm_apply_apply g,
    Central, mem_centralizer_singleton_iff,
    mem_centralizer_singleton_iff, ← ht]
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul, E.injective.eq_iff]


variable [DecidableEq α]
  (read : ∀ a i (t : ℤ), e.symm ⟨a,i,t⟩ = (τ ^ t) (e.symm ⟨a,i,0⟩))

include step read in
/-- Each single-coordinate rotation is exactly τ on its orbit and fixes the complement. -/
private theorem cycleMap (x : Label c) :
    e.symm.permCongrHom (cycle l x) = τ.cycleOf (e.symm ⟨x.1,x.2,0⟩) := by
  classical
  apply Perm.ext
  intro y
  obtain ⟨⟨a,i,t⟩,rfl⟩ := e.symm.surjective y
  have same : τ.SameCycle (e.symm ⟨x.1,x.2,0⟩) (e.symm ⟨a,i,t⟩) ↔ x = ⟨a,i⟩ := by
    constructor
    · rintro ⟨z,h⟩
      rw [← read] at h
      exact congrArg (fun p : Point l c => (⟨p.1,p.2.1⟩ : Label c)) (e.symm.injective h)
    · rintro rfl
      obtain ⟨z,rfl⟩ := ZMod.intCast_surjective t
      exact ⟨z,(read a i z).symm⟩
  simp only [Perm.cycleOf_apply, same]
  change e.symm (cycle l x (e (e.symm ⟨a,i,t⟩))) = _
  rw [apply_symm_apply]
  change e.symm ⟨a,i,t + (Pi.single x 1 : Offset l c) ⟨a,i⟩⟩ = _
  split
  · next h =>
      subst x
      rw [Pi.single_eq_same, symm_apply_eq, step, apply_symm_apply]
      rfl
  · next h => rw [Pi.single_eq_of_ne (Ne.symm h), add_zero]


variable [Fintype M] [∀ a, NeZero (l a)]

def basePoint (a : M) (i : Fin (c a)) := e.symm ⟨a,i,0⟩

/-- All three conclusions for the original permutation, relative to the chosen chart. -/
def GeneralConclusions : Prop :=
  ∃ Φ : Data l c ≃* centralizer ({τ} : Set (Perm α)),
    (∀ g a i (t : ℤ), (Φ g).val ((τ ^ t) (basePoint e a i)) =
      (τ ^ (t + ((g a).f ((g a).π i)).val : ℤ)) (basePoint e a ((g a).π i))) ∧
    Nat.card (centralizer ({τ} : Set (Perm α))) = (∏ a, l a ^ c a * (c a).factorial) ∧
    ∀ g, ((∀ a, (g a).π = 1) ↔ (Φ g).val ∈ Subgroup.closure
      (Set.range fun x : Label c => τ.cycleOf (basePoint e x.1 x.2))) ∧
      ((∀ a, (g a).f = 0) ↔ ∃ p : ∀ a, Perm (Fin (c a)),
        ∀ a i (t : ℤ), (Φ g).val ((τ ^ t) (basePoint e a i)) =
          (τ ^ t) (basePoint e a (p a i)))

include step read in
theorem transport (distinct : Injective l) : GeneralConclusions τ e := by
  obtain ⟨φ, action, card, groups⟩ := permuteCyclesAndRotateThem (c := c) distinct
  let E := e.symm.permCongrHom
  let T := (E.subgroupMap (Central l c)).trans (MulEquiv.subgroupCongr (centralMap τ e step))
  have atPoint (g : Data l c) (x : Point l c) :
      (T (φ g)).val (e.symm x) = e.symm ((φ g).val x) := by
    change e.symm ((φ g).val (e (e.symm x))) = _
    rw [apply_symm_apply]
  refine ⟨φ.trans T, ?_, (Nat.card_congr T.symm.toEquiv).trans card, ?_⟩
  · intro g a i t
    change (T (φ g)).val _ = _
    unfold basePoint
    rw [← read, ← read, atPoint, action, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  intro g
  constructor
  · rw [(groups g).1]
    have generators : (Set.range fun x : Label c => τ.cycleOf (basePoint e x.1 x.2)) =
        E.toMonoidHom '' Set.range (cycle (c := c) l) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun x => (cycleMap τ e step read x).symm)
    rw [generators, ← MonoidHom.map_closure]
    exact (mem_map_iff_mem (f := E.toMonoidHom) E.injective).symm
  · rw [(groups g).2]
    apply exists_congr
    intro p
    simp only [MulEquiv.trans_apply]
    unfold basePoint
    simp_rw [← read, atPoint, e.symm.injective.eq_iff]
    exact forall_congr' fun a => forall_congr' fun i => ZMod.intCast_surjective.forall

end Transport


variable [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private theorem sameOrbit (q : Orbits τ) (y : α) :
    τ.SameCycle q.out y ↔ (Quotient.mk'' y : Orbits τ) = q := by
  have eq : (Quotient.mk'' q.out : Orbits τ) = q := Quotient.out_eq q
  refine Iff.trans ?_ (show (Quotient.mk'' y : Orbits τ) = Quotient.mk'' q.out ↔ _ by rw [eq])
  rw [Quotient.eq'', orbitRel_apply, mem_orbit_iff]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨⟨τ ^ z, mem_zpowers_iff.mpr ⟨z,rfl⟩⟩,h⟩
  · rintro ⟨⟨g,hg⟩,h⟩
    obtain ⟨z,rfl⟩ := mem_zpowers_iff.mp hg
    exact ⟨z,h⟩

private theorem supportSize (q : Orbits τ) (h : τ q.out ≠ q.out) :
    (τ.cycleOf q.out).supportFinset.card = period τ q := by
  classical
  have eq : (↑(τ.cycleOf q.out).supportFinset : Set α) = orbit (zpowers τ) q.out := by
    ext y
    rw [Finset.mem_coe, Perm.mem_supportFinset_cycleOf_iff' h, sameOrbit,
      ← orbitRel.Quotient.mem_orbit]
    exact Set.ext_iff.mp (q.orbit_eq_orbit_out (φ := Quotient.out) Quotient.out_eq') y
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, eq, period, MulAction.minimalPeriod_eq_card, Nat.card_eq_fintype_card]

/-- Mathlib counts only nontrivial cycles in cycleType. The missing fibre is
in bijection with fixed points, one representative per singleton orbit. -/
theorem multiplicity_eq (a : Lengths τ) :
    multiplicity τ a = if a.val = 1 then Nat.card (fixedPoints τ)
      else τ.cycleType.count a.val := by
  classical
  let F := {q : Orbits τ // lengthOf τ q = a}
  have size (q : F) : period τ q.val = a.val := congrArg Subtype.val q.property
  have fixed (q : Orbits τ) : period τ q = 1 ↔ τ q.out = q.out :=
    minimalPeriod_eq_one_iff_isFixedPt
  split
  · next h =>
      let f : F → fixedPoints τ := fun q => ⟨q.val.out, (fixed _).mp ((size q).trans h)⟩
      refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
      · intro q r he
        exact Subtype.ext (Quotient.out_injective (congrArg Subtype.val he))
      · rintro ⟨x,hx⟩
        let q : Orbits τ := Quotient.mk'' x
        obtain ⟨z,hz⟩ := ((sameOrbit τ q x).mpr rfl).symm
        have out : q.out = x := hz.symm.trans (Perm.zpow_apply_eq_self_of_apply_eq_self hx z)
        have eq : period τ q = 1 := (fixed q).mpr (by rw [out]; exact hx)
        exact ⟨⟨q,Subtype.ext (eq.trans h.symm)⟩,Subtype.ext out⟩
  · next h =>
      have moved (q : F) : τ q.val.out ≠ q.val.out :=
        fun hx => h ((size q).symm.trans ((fixed _).mpr hx))
      let f : F → {d : τ.cycleFactorsFinset // (d.val : Perm α).supportFinset.card = a.val} :=
        fun q => ⟨⟨τ.cycleOf q.val.out, Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
          (Perm.mem_supportFinset_iff.mpr (moved q))⟩, (supportSize τ _ (moved q)).trans (size q)⟩
      rw [Perm.CycleType.count_def, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
      · intro q r he
        have sc := (Perm.sameCycle_iff_cycleOf_eq_of_mem_supportFinset
          (Perm.mem_supportFinset_iff.mpr (moved q)) (Perm.mem_supportFinset_iff.mpr (moved r))).mpr
            (congrArg (fun d => d.val.val) he)
        exact Subtype.ext (((sameOrbit τ _ _).mp sc).symm.trans (Quotient.out_eq _))
      · rintro ⟨⟨d,hd⟩,hs⟩
        obtain ⟨x,hx⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hd).1.nonempty_supportFinset
        let q : Orbits τ := Quotient.mk'' x
        have eq : d = τ.cycleOf q.out :=
          ((τ.eq_cycleOf_of_mem_cycleFactorsFinset_iff d hd x).mpr hx).trans
            ((sameOrbit τ q x).mpr rfl).cycleOf_eq.symm
        have hm := Perm.mem_supportFinset_iff.mp (Perm.cycleOf_mem_cycleFactorsFinset_iff.mp (eq ▸ hd :
          τ.cycleOf q.out ∈ τ.cycleFactorsFinset))
        have sz : period τ q = a.val := (supportSize τ q hm).symm.trans (by rw [← eq]; exact hs)
        exact ⟨⟨q,Subtype.ext sz⟩,Subtype.ext (Subtype.ext eq.symm)⟩


/-- The lengths that occur, counted with their orbit multiplicities. -/
def General : Prop :=
  letI : Fintype (Lengths τ) := Fintype.ofFinite _
  (∀ a : Lengths τ, 0 < a.val ∧ 0 < multiplicity τ a ∧
    multiplicity τ a = if a.val = 1 then Nat.card (fixedPoints τ)
      else τ.cycleType.count a.val) ∧
  (∑ a : Lengths τ, a.val * multiplicity τ a) = Fintype.card α ∧
  ∃ e : α ≃ Point (M := Lengths τ) Subtype.val (multiplicity τ),
    (∀ x, e (τ x) = tau _ _ (e x)) ∧
    (∀ a i (t : ℤ), e.symm ⟨a,i,t⟩ = (τ ^ t) (basePoint e a i)) ∧
    GeneralConclusions τ e

/-- grp.products.centraliser-as-wreath.proof-permute-cycles-and-rotate-them.
Choose coordinates, then carry Steps 2–7 back through the same equivalence. -/
theorem permuteCyclesAndRotateThemGeneral : General τ := by
  let : Fintype (Lengths τ) := Fintype.ofFinite _
  obtain ⟨e,step,read⟩ := coordinates τ
  refine ⟨fun a => ⟨Nat.pos_of_ne_zero (NeZero.ne _), multiplicity_pos τ a,
    multiplicity_eq τ a⟩, ?_, e, step, read, transport τ e step read Subtype.val_injective⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]

/-- grp.products.centraliser-as-wreath. All finite permutations, including the empty one. -/
theorem centraliserAsWreathGeneral : General τ :=
  permuteCyclesAndRotateThemGeneral τ

end

end Arche.Lessons.Products.CentraliserAsWreath

