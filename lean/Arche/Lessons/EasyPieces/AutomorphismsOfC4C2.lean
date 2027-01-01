import Mathlib

/-! Certificate of `x.grp.pgroups.automorphisms.07.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.AutomorphismsOfC4C2

/-- `G = C_4 × C_2`, written additively. -/
abbrev G : Type := ZMod 4 × ZMod 2

def x : G := (1, 0)
def y : G := (0, 1)

/-- The Frattini subgroup of `G`, as the radical of the additive subgroup lattice. -/
def phi : AddSubgroup G := Order.radical (AddSubgroup G)

/-- First projection followed by `ZMod 4 → ZMod 2`. -/
def f1 : G →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.comp
    (AddMonoidHom.fst (ZMod 4) (ZMod 2))

/-- Second projection. -/
def f2 : G →+ ZMod 2 :=
  AddMonoidHom.snd (ZMod 4) (ZMod 2)

def f3 : G →+ ZMod 2 := f1 + f2

def H1 : AddSubgroup G := AddMonoidHom.ker f1
def H2 : AddSubgroup G := AddMonoidHom.ker f2
def H3 : AddSubgroup G := AddMonoidHom.ker f3

lemma card_G : Nat.card G = 8 := by
  simp [G]

lemma isPGroup_mul : IsPGroup 2 (Multiplicative G) := by
  apply IsPGroup.of_card (n := 3)
  simp [card_G]

lemma coatom_index_eq_two (H : AddSubgroup G) (hH : IsCoatom H) : H.index = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hPG : IsPGroup 2 (Multiplicative G) := isPGroup_mul
  haveI : Group.IsNilpotent (Multiplicative G) := IsPGroup.isNilpotent hPG
  have hcoat' : IsCoatom (AddSubgroup.toSubgroup H) :=
    (OrderIso.isCoatom_iff AddSubgroup.toSubgroup H).mpr hH
  have hidx' : (AddSubgroup.toSubgroup H).index = 2 :=
    (IsPGroup.isCoatom_iff_index_eq_prime (p := 2) hPG).mp hcoat'
  simpa using hidx'

lemma mem_phi_iff (g : G) : g ∈ phi ↔ ∀ H : AddSubgroup G, IsCoatom H → g ∈ H := by
  rw [phi, Order.radical]
  simp [AddSubgroup.mem_iInf]

lemma two_smul_mem_phi : ∀ g : G, 2 • g ∈ phi := by
  intro g
  rw [mem_phi_iff]
  intro H hH
  exact AddSubgroup.two_smul_mem_of_index_two (coatom_index_eq_two H hH) g

lemma f1_surjective : Function.Surjective f1 := by
  intro z
  obtain ⟨a, ha⟩ := ZMod.castHom_surjective (m := 2) (n := 4) (by decide : 2 ∣ 4) z
  refine ⟨(a, 0), ?_⟩
  simpa [f1] using ha

lemma f2_surjective : Function.Surjective f2 := by
  intro z
  exact ⟨(0, z), rfl⟩

lemma index_ker_two_of_surjective (f : G →+ ZMod 2) (hf : Function.Surjective f) :
    (AddMonoidHom.ker f).index = 2 := by
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hf]
  simp [G]

lemma H1_coatom : IsCoatom H1 := by
  apply AddSubgroup.isCoatom_of_index_prime
  rw [H1, index_ker_two_of_surjective f1 f1_surjective]
  exact Nat.prime_two

lemma H2_coatom : IsCoatom H2 := by
  apply AddSubgroup.isCoatom_of_index_prime
  rw [H2, index_ker_two_of_surjective f2 f2_surjective]
  exact Nat.prime_two

noncomputable instance quotientModule : Module (ZMod 2) (G ⧸ phi) :=
  QuotientAddGroup.zmodModule (n := 2) two_smul_mem_phi

def q : G →+ G ⧸ phi := QuotientAddGroup.mk' phi

def GenPair (u v : G) : Prop :=
  AddSubgroup.closure ({u, v} : Set G) = ⊤

def CosetsFormBasis (u v : G) : Prop :=
  LinearIndependent (ZMod 2) ![q u, q v] ∧
    Submodule.span (ZMod 2) (Set.range ![q u, q v]) = ⊤

def GoodPair (u v : G) : Prop :=
  addOrderOf u = 4 ∧ addOrderOf v = 2 ∧ v ≠ 2 • u

lemma four_smul_eq_zero : ∀ g : G, 4 • g = 0 := by decide

lemma mem_H1_H2_iff (g : G) : g ∈ H1 ⊓ H2 ↔ g = 0 ∨ g = 2 • x := by
  rcases g with ⟨a, b⟩
  have hH1 : ((a, b) : G) ∈ H1 ↔ f1 (a, b) = 0 := by simp [H1]
  have hH2 : ((a, b) : G) ∈ H2 ↔ f2 (a, b) = 0 := by simp [H2]
  rw [AddSubgroup.mem_inf, hH1, hH2]
  fin_cases a <;> fin_cases b <;> decide

lemma phi_eq (g : G) : g ∈ phi ↔ g = 0 ∨ g = 2 • x := by
  constructor
  · intro hg
    have h1 : g ∈ H1 := Order.radical_le_coatom H1_coatom hg
    have h2 : g ∈ H2 := Order.radical_le_coatom H2_coatom hg
    exact (mem_H1_H2_iff g).mp ⟨h1, h2⟩
  · rintro (rfl | rfl)
    · exact phi.zero_mem
    · exact two_smul_mem_phi x

lemma inf_H1_H2_eq_phi : H1 ⊓ H2 = phi := by
  ext g
  rw [mem_H1_H2_iff, phi_eq]

lemma ker_prod_f1_f2_eq_phi : AddMonoidHom.ker (f1.prod f2) = phi := by
  rw [AddMonoidHom.ker_prod]
  simpa [H1, H2] using inf_H1_H2_eq_phi

lemma prod_f1_f2_surjective : Function.Surjective (f1.prod f2) := by
  rintro ⟨z1, z2⟩
  obtain ⟨a, ha⟩ := ZMod.castHom_surjective (m := 2) (n := 4) (by decide : 2 ∣ 4) z1
  refine ⟨(a, z2), ?_⟩
  ext
  · simpa [f1] using ha
  · simp [f2]

def fprod : G →+ ZMod 2 × ZMod 2 := f1.prod f2

noncomputable def quotient_equiv : G ⧸ phi ≃+ ZMod 2 × ZMod 2 :=
  QuotientAddGroup.liftEquiv (N := phi) (φ := fprod)
    prod_f1_f2_surjective ker_prod_f1_f2_eq_phi.symm

lemma quotient_equiv_q (g : G) : quotient_equiv (q g) = (f1 g, f2 g) := by
  simp [quotient_equiv, q, fprod]

lemma card_quotient : Nat.card (G ⧸ phi) = 4 := by
  rw [Nat.card_congr quotient_equiv.toEquiv]
  simp [G]

lemma finrank_quotient : Module.finrank (ZMod 2) (G ⧸ phi) = 2 := by
  haveI : Module.Finite (ZMod 2) (G ⧸ phi) :=
    (Module.finite_iff_finite (R := ZMod 2) (M := G ⧸ phi)).mpr inferInstance
  have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := G ⧸ phi)
  have hcard2 : Nat.card (ZMod 2) = 2 := by simp
  rw [card_quotient, hcard2] at hpow
  have h2 : (2 : ℕ) ^ Module.finrank (ZMod 2) (G ⧸ phi) = (2 : ℕ) ^ 2 := by
    rw [← hpow]
    norm_num
  exact Nat.pow_right_injective (by norm_num) h2


/-- The additive homomorphism `ZMod n →+ G` sending `1` to `a`, when `n • a = 0`. -/
noncomputable def zmodHom (n : ℕ) (a : G) (ha : n • a = 0) : ZMod n →+ G :=
  ZMod.lift n ⟨zmultiplesHom G a, by simpa using ha⟩

@[simp] lemma zmodHom_one (n : ℕ) [NeZero n] (a : G) (ha : n • a = 0) :
    zmodHom n a ha (1 : ZMod n) = a := by
  have h := ZMod.lift_coe n (f := ⟨zmultiplesHom G a, by simpa using ha⟩) (1 : ℤ)
  simpa [zmodHom] using h

noncomputable def mkHom (u v : G) (hv : 2 • v = 0) : G →+ G :=
  (zmodHom 4 u (four_smul_eq_zero u)).comp (AddMonoidHom.fst (ZMod 4) (ZMod 2)) +
    (zmodHom 2 v hv).comp (AddMonoidHom.snd (ZMod 4) (ZMod 2))

@[simp] lemma mkHom_x (u v : G) (hv : 2 • v = 0) : mkHom u v hv x = u := by
  haveI : NeZero 4 := ⟨by norm_num⟩
  haveI : NeZero 2 := ⟨by norm_num⟩
  simp [mkHom, x, zmodHom_one]

@[simp] lemma mkHom_y (u v : G) (hv : 2 • v = 0) : mkHom u v hv y = v := by
  haveI : NeZero 4 := ⟨by norm_num⟩
  haveI : NeZero 2 := ⟨by norm_num⟩
  simp [mkHom, y, zmodHom_one]

lemma mem_closure_xy (g : G) : g ∈ AddSubgroup.closure ({x, y} : Set G) := by
  rcases g with ⟨a, b⟩
  have hx : x ∈ AddSubgroup.closure ({x, y} : Set G) :=
    AddSubgroup.subset_closure (by simp)
  have hy : y ∈ AddSubgroup.closure ({x, y} : Set G) :=
    AddSubgroup.subset_closure (by simp)
  have h1 : a.val • x ∈ AddSubgroup.closure ({x, y} : Set G) := nsmul_mem hx a.val
  have h2 : b.val • y ∈ AddSubgroup.closure ({x, y} : Set G) := nsmul_mem hy b.val
  have h := add_mem h1 h2
  have heq : (a, b) = a.val • x + b.val • y := by
    ext <;> simp [x, y, ZMod.natCast_zmod_val]
  rw [heq]
  exact h

lemma closure_xy : AddSubgroup.closure ({x, y} : Set G) = ⊤ := by
  ext g
  simp [mem_closure_xy]

lemma eq_of_eqOn_xy {f g : G →+ G} (hx : f x = g x) (hy : f y = g y) : f = g := by
  apply AddMonoidHom.eq_of_eqOn_dense (s := ({x, y} : Set G)) closure_xy
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy


@[simp] lemma zmodHom_apply (n : ℕ) [NeZero n] (a : G) (ha : n • a = 0) (z : ZMod n) :
    zmodHom n a ha z = z.val • a := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [← Nat.smul_one_eq_cast, map_nsmul, zmodHom_one]

noncomputable def pairHom (u v : G) : (ZMod 4 × ZMod 4) →+ G :=
  ((zmodHom 4 u (four_smul_eq_zero u)).comp (AddMonoidHom.fst (ZMod 4) (ZMod 4))) +
  ((zmodHom 4 v (four_smul_eq_zero v)).comp (AddMonoidHom.snd (ZMod 4) (ZMod 4)))

lemma pairHom_apply (u v : G) (p : ZMod 4 × ZMod 4) :
    pairHom u v p = p.1.val • u + p.2.val • v := by
  haveI : NeZero 4 := ⟨by norm_num⟩
  simp [pairHom, zmodHom_apply]

lemma closure_pair_eq_range (u v : G) :
    AddSubgroup.closure ({u, v} : Set G) = (pairHom u v).range := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro z hz
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · refine ⟨(1, 0), ?_⟩
      rw [pairHom_apply]
      have h1 : (1 : ZMod 4).val = 1 := ZMod.val_one_eq_one_mod 4 |>.trans (by norm_num)
      have h0 : (0 : ZMod 4).val = 0 := ZMod.val_zero
      rw [h1, h0, one_nsmul, zero_nsmul, add_zero]
    · refine ⟨(0, 1), ?_⟩
      rw [pairHom_apply]
      have h1 : (1 : ZMod 4).val = 1 := ZMod.val_one_eq_one_mod 4 |>.trans (by norm_num)
      have h0 : (0 : ZMod 4).val = 0 := ZMod.val_zero
      rw [h1, h0, one_nsmul, zero_nsmul, zero_add]
  · rintro _ ⟨p, rfl⟩
    rw [pairHom_apply]
    exact add_mem (nsmul_mem (AddSubgroup.subset_closure (by simp)) p.1.val)
      (nsmul_mem (AddSubgroup.subset_closure (by simp)) p.2.val)

lemma mem_closure_pair (u v g : G) :
    g ∈ AddSubgroup.closure ({u, v} : Set G) ↔
      ∃ a b : ZMod 4, a.val • u + b.val • v = g := by
  rw [closure_pair_eq_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.2, (pairHom_apply u v p).symm⟩
  · rintro ⟨a, b, h⟩
    exact ⟨(a, b), by rw [pairHom_apply, h]⟩

lemma genPair_iff_explicit (u v : G) :
    GenPair u v ↔ ∀ g : G, ∃ a b : ZMod 4, a.val • u + b.val • v = g := by
  rw [GenPair]
  constructor
  · intro h g
    rw [← mem_closure_pair]
    rw [h]
    exact AddSubgroup.mem_top g
  · intro h
    refine le_antisymm le_top ?_
    intro g _
    rw [mem_closure_pair]
    exact h g

lemma addOrderOf_zmod_val (n : ℕ) [NeZero n] (a : ZMod n) :
    addOrderOf a = n / Nat.gcd n a.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact ZMod.addOrderOf_coe a.val (NeZero.ne n)

lemma addOrderOf_prod_val (u : G) :
    addOrderOf u = Nat.lcm (4 / Nat.gcd 4 u.1.val) (2 / Nat.gcd 2 u.2.val) := by
  haveI : NeZero 4 := ⟨by norm_num⟩
  haveI : NeZero 2 := ⟨by norm_num⟩
  rw [Prod.addOrderOf, addOrderOf_zmod_val 4, addOrderOf_zmod_val 2]

def Ord4 (u : G) : Prop := u.1.val = 1 ∨ u.1.val = 3

def Ord2 (u : G) : Prop := (u.1.val = 0 ∧ u.2.val = 1) ∨ u.1.val = 2

def Ord1 (u : G) : Prop := u.1.val = 0 ∧ u.2.val = 0

lemma addOrderOf_eq_four_iff (u : G) : addOrderOf u = 4 ↔ Ord4 u := by
  rcases u with ⟨a, b⟩
  rw [addOrderOf_prod_val]
  fin_cases a <;> fin_cases b <;> unfold Ord4 <;> decide

lemma addOrderOf_eq_two_iff' (u : G) : addOrderOf u = 2 ↔ Ord2 u := by
  rcases u with ⟨a, b⟩
  rw [addOrderOf_prod_val]
  fin_cases a <;> fin_cases b <;> unfold Ord2 <;> decide

lemma addOrderOf_eq_one_iff' (u : G) : addOrderOf u = 1 ↔ Ord1 u := by
  rcases u with ⟨a, b⟩
  rw [addOrderOf_prod_val]
  fin_cases a <;> fin_cases b <;> unfold Ord1 <;> decide

lemma addOrderOf_cases (u : G) :
    addOrderOf u = 4 ∨ addOrderOf u = 2 ∨ addOrderOf u = 1 := by
  rcases u with ⟨a, b⟩
  rw [addOrderOf_prod_val]
  fin_cases a <;> fin_cases b <;> decide

def Q (u v : G) : Prop :=
  u ≠ 0 ∧ u ≠ 2 • x ∧ v ≠ 0 ∧ v ≠ 2 • x ∧ u - v ≠ 0 ∧ u - v ≠ 2 • x

instance (u : G) : Decidable (Ord4 u) := by unfold Ord4; infer_instance
instance (u : G) : Decidable (Ord2 u) := by unfold Ord2; infer_instance
instance (u : G) : Decidable (Ord1 u) := by unfold Ord1; infer_instance
instance (u v : G) : Decidable (Q u v) := by unfold Q; infer_instance

lemma natCard_subtype_congr {α : Type*} {p q : α → Prop}
    (h : ∀ a, p a ↔ q a) :
    Nat.card {a : α // p a} = Nat.card {a : α // q a} :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

lemma card_Q : Nat.card {p : G × G // Q p.1 p.2} = 24 := by
  rw [Nat.card_eq_fintype_card]
  decide



abbrev V2 : Type := ZMod 2 × ZMod 2

def Basis2 (a b : V2) : Prop := a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b

instance (a b : V2) : Decidable (Basis2 a b) := by
  unfold Basis2; infer_instance

noncomputable def quotientLin : (G ⧸ phi) ≃ₗ[ZMod 2] V2 :=
  quotient_equiv.toLinearEquiv
    (fun c y => by
      have h1 : c • y = c.val • y := by
        conv_lhs => rw [← ZMod.natCast_zmod_val c]
        rw [Nat.cast_smul_eq_nsmul]
      have h2 : c • quotient_equiv y = c.val • quotient_equiv y := by
        conv_lhs => rw [← ZMod.natCast_zmod_val c]
        rw [Nat.cast_smul_eq_nsmul]
      rw [h1, h2, map_nsmul])

lemma quotientLin_q (g : G) : quotientLin (q g) = (f1 g, f2 g) := by
  change quotient_equiv (q g) = (f1 g, f2 g)
  exact quotient_equiv_q g

lemma li_linearEquiv_iff {ι : Type*} (e : (G ⧸ phi) ≃ₗ[ZMod 2] V2)
    (v : ι → G ⧸ phi) :
    LinearIndependent (ZMod 2) (e ∘ v) ↔ LinearIndependent (ZMod 2) v := by
  apply LinearMap.linearIndependent_iff (e : (G ⧸ phi) →ₗ[ZMod 2] V2)
  rw [LinearMap.ker_eq_bot']
  intro x hx
  exact e.injective (by simpa using hx)

lemma span_quotientLin_iff (s : Set (G ⧸ phi)) :
    Submodule.span (ZMod 2) (quotientLin '' s) = ⊤ ↔
      Submodule.span (ZMod 2) s = ⊤ := by
  constructor
  · intro h
    have hmap : (Submodule.span (ZMod 2) s).map
        (quotientLin : (G ⧸ phi) →ₗ[ZMod 2] V2) = ⊤ := by
      rw [Submodule.map_span]
      exact h
    apply Submodule.map_injective_of_injective
      (f := (quotientLin : (G ⧸ phi) →ₗ[ZMod 2] V2)) quotientLin.injective
    rw [hmap, Submodule.map_top]
    exact (LinearMap.range_eq_top.mpr quotientLin.surjective).symm
  · intro h
    have hmap : (Submodule.span (ZMod 2) s).map
        (quotientLin : (G ⧸ phi) →ₗ[ZMod 2] V2) = ⊤ := by
      rw [h, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr quotientLin.surjective
    rwa [Submodule.map_span] at hmap

lemma range_vec2 (a b : V2) :
    Set.range (![a, b] : Fin 2 → V2) = ({a, b} : Set V2) := by
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro hw
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

lemma li_V2_iff (a b : V2) :
    LinearIndependent (ZMod 2) (![a, b] : Fin 2 → V2) ↔ Basis2 a b := by
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> decide

lemma span_V2_iff (a b : V2) :
    Submodule.span (ZMod 2) (Set.range (![a, b] : Fin 2 → V2)) = ⊤ ↔
      Basis2 a b := by
  rw [range_vec2]
  have htop : Submodule.span (ZMod 2) ({a, b} : Set V2) = ⊤ ↔
      ∀ w : V2, ∃ s t : ZMod 2, s • a + t • b = w := by
    constructor
    · intro h w
      have hw : w ∈ Submodule.span (ZMod 2) ({a, b} : Set V2) := by
        rw [h]; simp
      exact (Submodule.mem_span_pair).mp hw
    · intro h
      apply le_antisymm le_top
      intro w _
      exact (Submodule.mem_span_pair).mpr (h w)
  rw [htop]
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> decide

lemma cosetsFormBasis_iff_pairImages (u v : G) :
    CosetsFormBasis u v ↔
      LinearIndependent (ZMod 2) ![quotientLin (q u), quotientLin (q v)] ∧
      Submodule.span (ZMod 2)
        (Set.range ![quotientLin (q u), quotientLin (q v)]) = ⊤ := by
  unfold CosetsFormBasis
  constructor
  · rintro ⟨hli, hsp⟩
    have hli' : LinearIndependent (ZMod 2) (quotientLin ∘ ![q u, q v]) := by
      rwa [li_linearEquiv_iff quotientLin ![q u, q v]]
    have hli'' : LinearIndependent (ZMod 2)
        ![quotientLin (q u), quotientLin (q v)] := by
      convert hli' using 1
      funext i; fin_cases i <;> rfl
    have hsp' : Submodule.span (ZMod 2)
        (quotientLin '' Set.range ![q u, q v]) = ⊤ := by
      rw [span_quotientLin_iff]
      exact hsp
    have hsp'' : Submodule.span (ZMod 2)
        (Set.range ![quotientLin (q u), quotientLin (q v)]) = ⊤ := by
      have hrange : quotientLin '' Set.range ![q u, q v] =
          Set.range ![quotientLin (q u), quotientLin (q v)] := by
        rw [← Set.range_comp]
        congr 1
        funext i; fin_cases i <;> rfl
      rwa [hrange] at hsp' 
    exact ⟨hli'', hsp''⟩
  · rintro ⟨hli, hsp⟩
    constructor
    · rw [← li_linearEquiv_iff quotientLin ![q u, q v]]
      convert hli using 1
      funext i; fin_cases i <;> rfl
    · have hsp' : Submodule.span (ZMod 2)
          (quotientLin '' Set.range ![q u, q v]) = ⊤ := by
        have hrange : quotientLin '' Set.range ![q u, q v] =
            Set.range ![quotientLin (q u), quotientLin (q v)] := by
          rw [← Set.range_comp]
          congr 1
          funext i; fin_cases i <;> rfl
        rw [hrange]
        exact hsp
      exact (span_quotientLin_iff _).mp hsp'

lemma cosetsFormBasis_iff_Basis2 (u v : G) :
    CosetsFormBasis u v ↔ Basis2 (f1 u, f2 u) (f1 v, f2 v) := by
  rw [cosetsFormBasis_iff_pairImages]
  have hli : LinearIndependent (ZMod 2) ![quotientLin (q u), quotientLin (q v)] ↔
      LinearIndependent (ZMod 2) ![(f1 u, f2 u), (f1 v, f2 v)] := by
    simp [quotientLin_q]
  have hsp : Submodule.span (ZMod 2)
        (Set.range ![quotientLin (q u), quotientLin (q v)]) = ⊤ ↔
      Submodule.span (ZMod 2)
        (Set.range ![(f1 u, f2 u), (f1 v, f2 v)]) = ⊤ := by
    simp [quotientLin_q]
  rw [hli, hsp, li_V2_iff, span_V2_iff]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨h, h⟩

def GP (u v : G) : Prop :=
  ∀ g : G, ∃ a b : ZMod 4, a.val • u + b.val • v = g

instance (u v : G) : Decidable (GP u v) := by
  unfold GP; infer_instance

lemma GP_iff_Basis2 (u v : G) :
    GP u v ↔ Basis2 (f1 u, f2 u) (f1 v, f2 v) := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;> decide

lemma genPair_iff_Basis2 (u v : G) :
    GenPair u v ↔ Basis2 (f1 u, f2 u) (f1 v, f2 v) := by
  exact (genPair_iff_explicit u v).trans (GP_iff_Basis2 u v)

lemma pair_f_eq_zero_iff (g : G) : (f1 g, f2 g) = 0 ↔ g ∈ phi := by
  have hm : g ∈ AddMonoidHom.ker (f1.prod f2) ↔ g ∈ phi := by
    rw [ker_prod_f1_f2_eq_phi]
  have hm2 : (f1.prod f2) g = 0 ↔ g ∈ phi :=
    AddMonoidHom.mem_ker.symm.trans hm
  simpa [fprod] using hm2

lemma pair_f_ne_zero_iff (g : G) :
    (f1 g, f2 g) ≠ 0 ↔ g ≠ 0 ∧ g ≠ 2 • x := by
  rw [show ((f1 g, f2 g) ≠ 0) ↔ ¬ ((f1 g, f2 g) = 0) from Iff.rfl,
    pair_f_eq_zero_iff, phi_eq]
  tauto

lemma pair_f_eq_pair_f_iff (u v : G) :
    (f1 u, f2 u) = (f1 v, f2 v) ↔ u - v = 0 ∨ u - v = 2 • x := by
  rw [← sub_eq_zero]
  have hsub : (f1 u, f2 u) - (f1 v, f2 v) =
      (f1 (u - v), f2 (u - v)) := by simp
  rw [hsub, pair_f_eq_zero_iff, phi_eq]

lemma genPair_iff_Q (u v : G) : GenPair u v ↔ Q u v := by
  rw [genPair_iff_Basis2]
  unfold Basis2 Q
  rw [pair_f_ne_zero_iff u, pair_f_ne_zero_iff v]
  constructor
  · rintro ⟨hu, hv, huv⟩
    have hne : ¬ (u - v = 0 ∨ u - v = 2 • x) := by
      intro h
      exact huv ((pair_f_eq_pair_f_iff u v).mpr h)
    exact ⟨hu.1, hu.2, hv.1, hv.2, fun h => hne (Or.inl h),
      fun h => hne (Or.inr h)⟩
  · rintro ⟨hu1, hu2, hv1, hv2, huv1, huv2⟩
    refine ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ?_⟩
    intro heq
    rcases (pair_f_eq_pair_f_iff u v).mp heq with h | h
    · exact huv1 h
    · exact huv2 h

lemma card_generatingPairs :
    Nat.card {p : G × G // GenPair p.1 p.2} = 24 := by
  have h := natCard_subtype_congr (α := G × G)
    (p := fun p => GenPair p.1 p.2) (q := fun p => Q p.1 p.2)
    (fun p => genPair_iff_Q p.1 p.2)
  rw [h]
  exact card_Q


lemma genPair_iff_CosetsFormBasis (u v : G) :
    GenPair u v ↔ CosetsFormBasis u v :=
  (genPair_iff_Basis2 u v).trans (cosetsFormBasis_iff_Basis2 u v).symm

lemma not_GP_zero (u : G) : ¬ GP u 0 := by
  rcases u with ⟨u1, u2⟩
  fin_cases u1 <;> fin_cases u2 <;> decide

lemma closure_single_eq_pair_zero (u : G) :
    AddSubgroup.closure ({u} : Set G) = AddSubgroup.closure ({u, 0} : Set G) := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact AddSubgroup.subset_closure (by simp)
  · rw [AddSubgroup.closure_le]
    intro z hz
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact AddSubgroup.subset_closure (by simp)
    · exact zero_mem _

lemma single_not_top (u : G) : AddSubgroup.closure ({u} : Set G) ≠ ⊤ := by
  intro h
  have hGen : GenPair u 0 := by
    rw [GenPair, ← closure_single_eq_pair_zero]
    exact h
  exact not_GP_zero u ((genPair_iff_explicit u 0).mp hGen)

lemma addOrderOf_x : addOrderOf x = 4 := by
  rw [addOrderOf_prod_val x]
  have h1 : x.1.val = 1 := by
    rw [show x.1 = (1 : ZMod 4) from rfl, ZMod.val_one_eq_one_mod]
  have h2 : x.2.val = 0 := by
    rw [show x.2 = (0 : ZMod 2) from rfl, ZMod.val_zero]
  rw [h1, h2]
  norm_num

lemma addOrderOf_y : addOrderOf y = 2 := by
  rw [addOrderOf_prod_val y]
  have h1 : y.1.val = 0 := by
    rw [show y.1 = (0 : ZMod 4) from rfl, ZMod.val_zero]
  have h2 : y.2.val = 1 := by
    rw [show y.2 = (1 : ZMod 2) from rfl, ZMod.val_one_eq_one_mod]
  rw [h1, h2]
  norm_num

lemma addOrderOf_map_eq (f : G →+ G) (hf : Function.Injective f) (g : G) :
    addOrderOf (f g) = addOrderOf g := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    rw [← map_nsmul]
    rw [addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl, map_zero]
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    apply hf
    rw [map_zero, map_nsmul, addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl]

lemma addOrderOf_aut (α : AddAut G) (g : G) :
    addOrderOf (α g) = addOrderOf g :=
  addOrderOf_map_eq α.toAddMonoidHom α.injective g

lemma eq_of_eqOn_genPair {u v : G} (h : GenPair u v) {f g : G →+ G}
    (hu : f u = g u) (hv : f v = g v) : f = g := by
  unfold GenPair at h
  apply AddMonoidHom.eq_of_eqOn_dense (s := ({u, v} : Set G)) h
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact hu
  · exact hv

lemma aut_genPair (α : AddAut G) : GenPair (α x) (α y) := by
  unfold GenPair
  have himage : α.toAddMonoidHom '' ({x, y} : Set G) = ({α x, α y} : Set G) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> simp
    · intro hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨x, by simp, rfl⟩
      · exact ⟨y, by simp, rfl⟩
  calc AddSubgroup.closure ({α x, α y} : Set G)
      = AddSubgroup.closure (α.toAddMonoidHom '' ({x, y} : Set G)) := by rw [himage]
    _ = (AddSubgroup.closure ({x, y} : Set G)).map α.toAddMonoidHom :=
        (AddMonoidHom.map_closure α.toAddMonoidHom _).symm
    _ = ⊤ := by
        rw [closure_xy, AddSubgroup.map_top]
        exact AddMonoidHom.range_eq_top.mpr α.surjective

lemma pairMap_injective :
    Function.Injective (fun α : AddAut G => (α x, α y)) := by
  intro α β h
  have hx : α x = β x := congrArg Prod.fst h
  have hy : α y = β y := congrArg Prod.snd h
  apply AddEquiv.ext
  intro g
  have hhom : α.toAddMonoidHom = β.toAddMonoidHom :=
    eq_of_eqOn_genPair (by unfold GenPair; exact closure_xy) hx hy
  exact congrArg (fun f : G →+ G => f g) hhom

lemma genPair_yx : GenPair y x := by
  rw [genPair_iff_Basis2]
  decide

lemma no_aut_x_to_y : ¬ ∃ α : AddAut G, α x = y := by
  rintro ⟨α, hα⟩
  have h1 : addOrderOf y = addOrderOf x := by
    rw [← hα]
    exact addOrderOf_aut α x
  rw [addOrderOf_x, addOrderOf_y] at h1
  norm_num at h1

lemma aut_image_relations (u v : G) (α : AddAut G)
    (hx : α x = u) (hy : α y = v) : 4 • u = 0 ∧ 2 • v = 0 := by
  constructor
  · exact four_smul_eq_zero u
  · rw [← hy, ← map_nsmul]
    have h2y : 2 • y = 0 := by
      decide
    rw [h2y, map_zero]

lemma exists_hom_of_relations (u v : G) (hu : 4 • u = 0) (hv : 2 • v = 0) :
    ∃ f : G →+ G, f x = u ∧ f y = v :=
  ⟨mkHom u v hv, mkHom_x u v hv, mkHom_y u v hv⟩


lemma two_smul_eq_2x_of_ord4 (u : G) (hu : Ord4 u) : 2 • u = 2 • x := by
  revert hu
  revert u
  decide

lemma ord42_good_implies_Q (u v : G) (hu : Ord4 u) (hv : Ord2 v)
    (hne : v ≠ 2 • u) : Q u v := by
  revert u v
  decide

lemma goodPair_implies_Q {u v : G} (h : GoodPair u v) : Q u v := by
  obtain ⟨hu, hv, hne⟩ := h
  exact ord42_good_implies_Q u v ((addOrderOf_eq_four_iff u).mp hu)
    ((addOrderOf_eq_two_iff' v).mp hv) hne

lemma goodPair_implies_genPair {u v : G} (h : GoodPair u v) : GenPair u v :=
  (genPair_iff_Q u v).mpr (goodPair_implies_Q h)

lemma genPair_goodPair_of_42 {u v : G} (h : GenPair u v)
    (hu : addOrderOf u = 4) (hv : addOrderOf v = 2) : GoodPair u v := by
  refine ⟨hu, hv, ?_⟩
  intro h2
  have hq : Q u v := (genPair_iff_Q u v).mp h
  have hu' : Ord4 u := (addOrderOf_eq_four_iff u).mp hu
  have hv2x : v ≠ 2 • x := hq.2.2.2.1
  apply hv2x
  rw [h2, two_smul_eq_2x_of_ord4 u hu']

lemma Q_44_sub (u v : G) (hQ : Q u v) (hu : Ord4 u) (hv : Ord4 v) :
    Ord2 (u - v) ∧ u - v ≠ 2 • u := by
  revert u v
  decide

lemma card_order4 : Nat.card {u : G // addOrderOf u = 4} = 4 := by
  have h := natCard_subtype_congr (α := G)
    (p := fun u => addOrderOf u = 4) (q := fun u => Ord4 u)
    (fun u => addOrderOf_eq_four_iff u)
  rw [h, Nat.card_eq_fintype_card]
  decide

lemma card_order2_excluding (u : G) (hu : addOrderOf u = 4) :
    Nat.card {v : G // addOrderOf v = 2 ∧ v ≠ 2 • u} = 2 := by
  have hu' : Ord4 u := (addOrderOf_eq_four_iff u).mp hu
  rw [two_smul_eq_2x_of_ord4 u hu']
  have h := natCard_subtype_congr (α := G)
    (p := fun v => addOrderOf v = 2 ∧ v ≠ 2 • x)
    (q := fun v => Ord2 v ∧ v ≠ 2 • x)
    (fun v => by rw [addOrderOf_eq_two_iff' v])
  rw [h, Nat.card_eq_fintype_card]
  decide

lemma card_goodPairs : Nat.card {p : G × G // GoodPair p.1 p.2} = 8 := by
  have h := natCard_subtype_congr (α := G × G)
    (p := fun p => GoodPair p.1 p.2)
    (q := fun p => Ord4 p.1 ∧ Ord2 p.2 ∧ p.2 ≠ 2 • p.1)
    (fun p => by
      unfold GoodPair
      rw [addOrderOf_eq_four_iff, addOrderOf_eq_two_iff'])
  rw [h, Nat.card_eq_fintype_card]
  decide

lemma aut_genPair_of (α : AddAut G) {u v : G} (h : GenPair u v) :
    GenPair (α u) (α v) := by
  unfold GenPair at h ⊢
  have himage : α.toAddMonoidHom '' ({u, v} : Set G) = ({α u, α v} : Set G) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> simp
    · intro hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨u, by simp, rfl⟩
      · exact ⟨v, by simp, rfl⟩
  calc AddSubgroup.closure ({α u, α v} : Set G)
      = AddSubgroup.closure (α.toAddMonoidHom '' ({u, v} : Set G)) := by rw [himage]
    _ = (AddSubgroup.closure ({u, v} : Set G)).map α.toAddMonoidHom :=
        (AddMonoidHom.map_closure α.toAddMonoidHom _).symm
    _ = ⊤ := by
        rw [h, AddSubgroup.map_top]
        exact AddMonoidHom.range_eq_top.mpr α.surjective

lemma aut_pair_injective {u v : G} (h : GenPair u v) :
    Function.Injective (fun α : AddAut G => (α u, α v)) := by
  intro α β hab
  have hu : α u = β u := congrArg Prod.fst hab
  have hv : α v = β v := congrArg Prod.snd hab
  apply AddEquiv.ext
  intro g
  have hhom : α.toAddMonoidHom = β.toAddMonoidHom := eq_of_eqOn_genPair h hu hv
  exact congrArg (fun f : G →+ G => f g) hhom

lemma exists_aut_of_goodPair {u v : G} (h : GoodPair u v) :
    ∃ α : AddAut G, α x = u ∧ α y = v := by
  obtain ⟨hu, hv, hne⟩ := h
  have h4 : 4 • u = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hu]
  have h2 : 2 • v = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hv]
  obtain ⟨f, hfx, hfy⟩ := exists_hom_of_relations u v h4 h2
  have hgp : GenPair u v := goodPair_implies_genPair ⟨hu, hv, hne⟩
  have hsurj : Function.Surjective f := by
    have hle : AddSubgroup.closure ({u, v} : Set G) ≤ f.range := by
      rw [AddSubgroup.closure_le]
      intro z hz
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact AddMonoidHom.mem_range.mpr ⟨x, hfx⟩
      · exact AddMonoidHom.mem_range.mpr ⟨y, hfy⟩
    have htop : f.range = ⊤ := by
      apply top_unique
      rw [← hgp]
      exact hle
    intro g
    have hg : g ∈ f.range := by rw [htop]; exact AddSubgroup.mem_top g
    exact AddMonoidHom.mem_range.mp hg
  have hinj : Function.Injective f :=
    (Finite.injective_iff_surjective (f := ⇑f)).mpr hsurj
  refine ⟨AddEquiv.ofBijective f ⟨hinj, hsurj⟩, ?_, ?_⟩
  · change f x = u
    exact hfx
  · change f y = v
    exact hfy

lemma exists_aut_iff_goodPair (u v : G) :
    (∃ α : AddAut G, α x = u ∧ α y = v) ↔ GoodPair u v := by
  constructor
  · rintro ⟨α, hx, hy⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hx, addOrderOf_aut, addOrderOf_x]
    · rw [← hy, addOrderOf_aut, addOrderOf_y]
    · intro h
      have hbad : y = 2 • x := by
        apply α.injective
        calc α y = v := hy
          _ = 2 • u := by rw [h]
          _ = 2 • α x := by rw [hx]
          _ = α (2 • x) := by rw [← map_nsmul]
      have hy2 : y ≠ 2 • x := by decide
      exact hy2 hbad
  · exact fun h => exists_aut_of_goodPair h

noncomputable def autEquivGoodPair :
    AddAut G ≃ {p : G × G // GoodPair p.1 p.2} :=
  Equiv.ofBijective
    (fun α : AddAut G =>
      (⟨(α x, α y), (exists_aut_iff_goodPair (α x) (α y)).mp ⟨α, rfl, rfl⟩⟩ :
        {p : G × G // GoodPair p.1 p.2}))
    (by
      constructor
      · intro α β h
        apply pairMap_injective
        exact congrArg Subtype.val h
      · rintro ⟨⟨u, v⟩, hp⟩
        obtain ⟨α, hx, hy⟩ := (exists_aut_iff_goodPair u v).mpr hp
        exact ⟨α, Subtype.ext (Prod.ext hx hy)⟩)

lemma card_AddAut : Nat.card (AddAut G) = 8 := by
  rw [Nat.card_congr autEquivGoodPair, card_goodPairs]

lemma ord42_card_aux :
    Nat.card {p : G × G // Q p.1 p.2 ∧ Ord4 p.1 ∧ Ord2 p.2} = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma ord44_card_aux :
    Nat.card {p : G × G // Q p.1 p.2 ∧ Ord4 p.1 ∧ Ord4 p.2} = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma ord24_card_aux :
    Nat.card {p : G × G // Q p.1 p.2 ∧ Ord2 p.1 ∧ Ord4 p.2} = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma card_genPair_42 :
    Nat.card {p : G × G // GenPair p.1 p.2 ∧ addOrderOf p.1 = 4 ∧ addOrderOf p.2 = 2} = 8 := by
  have h := natCard_subtype_congr (α := G × G)
    (p := fun p => GenPair p.1 p.2 ∧ addOrderOf p.1 = 4 ∧ addOrderOf p.2 = 2)
    (q := fun p => Q p.1 p.2 ∧ Ord4 p.1 ∧ Ord2 p.2)
    (fun p => by
      constructor
      · rintro ⟨hg, h1, h2⟩
        exact ⟨(genPair_iff_Q _ _).mp hg, (addOrderOf_eq_four_iff _).mp h1,
          (addOrderOf_eq_two_iff' _).mp h2⟩
      · rintro ⟨hq, h1, h2⟩
        exact ⟨(genPair_iff_Q _ _).mpr hq, (addOrderOf_eq_four_iff _).mpr h1,
          (addOrderOf_eq_two_iff' _).mpr h2⟩)
  rw [h]
  exact ord42_card_aux

lemma card_genPair_44 :
    Nat.card {p : G × G // GenPair p.1 p.2 ∧ addOrderOf p.1 = 4 ∧ addOrderOf p.2 = 4} = 8 := by
  have h := natCard_subtype_congr (α := G × G)
    (p := fun p => GenPair p.1 p.2 ∧ addOrderOf p.1 = 4 ∧ addOrderOf p.2 = 4)
    (q := fun p => Q p.1 p.2 ∧ Ord4 p.1 ∧ Ord4 p.2)
    (fun p => by
      constructor
      · rintro ⟨hg, h1, h2⟩
        exact ⟨(genPair_iff_Q _ _).mp hg, (addOrderOf_eq_four_iff _).mp h1,
          (addOrderOf_eq_four_iff _).mp h2⟩
      · rintro ⟨hq, h1, h2⟩
        exact ⟨(genPair_iff_Q _ _).mpr hq, (addOrderOf_eq_four_iff _).mpr h1,
          (addOrderOf_eq_four_iff _).mpr h2⟩)
  rw [h]
  exact ord44_card_aux

lemma card_genPair_24 :
    Nat.card {p : G × G // GenPair p.1 p.2 ∧ addOrderOf p.1 = 2 ∧ addOrderOf p.2 = 4} = 8 := by
  have h := natCard_subtype_congr (α := G × G)
    (p := fun p => GenPair p.1 p.2 ∧ addOrderOf p.1 = 2 ∧ addOrderOf p.2 = 4)
    (q := fun p => Q p.1 p.2 ∧ Ord2 p.1 ∧ Ord4 p.2)
    (fun p => by
      constructor
      · rintro ⟨hg, h1, h2⟩
        exact ⟨(genPair_iff_Q _ _).mp hg, (addOrderOf_eq_two_iff' _).mp h1,
          (addOrderOf_eq_four_iff _).mp h2⟩
      · rintro ⟨hq, h1, h2⟩
        exact ⟨(genPair_iff_Q _ _).mpr hq, (addOrderOf_eq_two_iff' _).mpr h1,
          (addOrderOf_eq_four_iff _).mpr h2⟩)
  rw [h]
  exact ord24_card_aux

lemma genPair_order_pattern_Q (u v : G) (hQ : Q u v) :
    (Ord4 u ∧ Ord2 v) ∨ (Ord4 u ∧ Ord4 v) ∨ (Ord2 u ∧ Ord4 v) := by
  revert u v
  decide

lemma genPair_order_pattern {u v : G} (h : GenPair u v) :
    (addOrderOf u = 4 ∧ addOrderOf v = 2) ∨
    (addOrderOf u = 4 ∧ addOrderOf v = 4) ∨
    (addOrderOf u = 2 ∧ addOrderOf v = 4) := by
  have hq := (genPair_iff_Q u v).mp h
  rcases genPair_order_pattern_Q u v hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨(addOrderOf_eq_four_iff u).mpr h1, (addOrderOf_eq_two_iff' v).mpr h2⟩
  · right; left
    exact ⟨(addOrderOf_eq_four_iff u).mpr h1, (addOrderOf_eq_four_iff v).mpr h2⟩
  · right; right
    exact ⟨(addOrderOf_eq_two_iff' u).mpr h1, (addOrderOf_eq_four_iff v).mpr h2⟩

lemma Q_44_sub' (u v : G) (hQ : Q u v) (hu : Ord4 u) (hv : Ord4 v) :
    Ord2 (v - u) ∧ v - u ≠ 2 • u := by
  revert u v
  decide

lemma exists_aut_of_genPair_42 {u v : G} (h : GenPair u v)
    (hu : addOrderOf u = 4) (hv : addOrderOf v = 2) :
    ∃ α : AddAut G, α x = u ∧ α y = v :=
  (exists_aut_iff_goodPair u v).mpr (genPair_goodPair_of_42 h hu hv)

lemma exists_aut_of_genPair_44 {u v : G} (h : GenPair u v)
    (hu : addOrderOf u = 4) (hv : addOrderOf v = 4) :
    ∃ α : AddAut G, α x = u ∧ α (x + y) = v := by
  have hQ := (genPair_iff_Q u v).mp h
  have hu' : Ord4 u := (addOrderOf_eq_four_iff u).mp hu
  have hv' : Ord4 v := (addOrderOf_eq_four_iff v).mp hv
  obtain ⟨h2, hne⟩ := Q_44_sub' u v hQ hu' hv'
  have hgood : GoodPair u (v - u) :=
    ⟨hu, (addOrderOf_eq_two_iff' (v - u)).mpr h2, hne⟩
  obtain ⟨α, hx, hy⟩ := (exists_aut_iff_goodPair u (v - u)).mpr hgood
  refine ⟨α, hx, ?_⟩
  calc α (x + y) = α x + α y := map_add α x y
    _ = u + (v - u) := by rw [hx, hy]
    _ = v := by abel

lemma exists_aut_of_genPair_24 {u v : G} (h : GenPair u v)
    (hu : addOrderOf u = 2) (hv : addOrderOf v = 4) :
    ∃ α : AddAut G, α y = u ∧ α x = v := by
  have hQ := (genPair_iff_Q u v).mp h
  have hv' : Ord4 v := (addOrderOf_eq_four_iff v).mp hv
  have h2v : 2 • v = 2 • x := two_smul_eq_2x_of_ord4 v hv'
  have hne : u ≠ 2 • v := by
    rw [h2v]
    exact hQ.2.1
  have hgood : GoodPair v u := ⟨hv, hu, hne⟩
  obtain ⟨α, hx, hy⟩ := (exists_aut_iff_goodPair v u).mpr hgood
  exact ⟨α, hy, hx⟩

lemma exists_aut_of_pair_representatives {a b p1 p2 q1 q2 : G}
    (hp : ∃ α : AddAut G, α a = p1 ∧ α b = p2)
    (hq : ∃ α : AddAut G, α a = q1 ∧ α b = q2) :
    ∃ γ : AddAut G, γ p1 = q1 ∧ γ p2 = q2 := by
  obtain ⟨β, hβ1, hβ2⟩ := hp
  obtain ⟨α, hα1, hα2⟩ := hq
  refine ⟨β.symm.trans α, ?_, ?_⟩
  · show α (β.symm p1) = q1
    rw [← hβ1, β.symm_apply_apply, hα1]
  · show α (β.symm p2) = q2
    rw [← hβ2, β.symm_apply_apply, hα2]

lemma aut_orbit_iff_orders {p q : G × G}
    (hp : GenPair p.1 p.2) (hq : GenPair q.1 q.2) :
    (∃ α : AddAut G, α p.1 = q.1 ∧ α p.2 = q.2) ↔
      (addOrderOf p.1 = addOrderOf q.1 ∧ addOrderOf p.2 = addOrderOf q.2) := by
  constructor
  · rintro ⟨α, h1, h2⟩
    constructor
    · rw [← h1, addOrderOf_aut]
    · rw [← h2, addOrderOf_aut]
  · rintro ⟨ho1, ho2⟩
    rcases genPair_order_pattern hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · have hq1 : addOrderOf q.1 = 4 := by rw [← ho1, hp1]
      have hq2 : addOrderOf q.2 = 2 := by rw [← ho2, hp2]
      exact exists_aut_of_pair_representatives
        (exists_aut_of_genPair_42 hp hp1 hp2)
        (exists_aut_of_genPair_42 hq hq1 hq2)
    · have hq1 : addOrderOf q.1 = 4 := by rw [← ho1, hp1]
      have hq2 : addOrderOf q.2 = 4 := by rw [← ho2, hp2]
      exact exists_aut_of_pair_representatives
        (exists_aut_of_genPair_44 hp hp1 hp2)
        (exists_aut_of_genPair_44 hq hq1 hq2)
    · have hq1 : addOrderOf q.1 = 2 := by rw [← ho1, hp1]
      have hq2 : addOrderOf q.2 = 4 := by rw [← ho2, hp2]
      exact exists_aut_of_pair_representatives
        (exists_aut_of_genPair_24 hp hp1 hp2)
        (exists_aut_of_genPair_24 hq hq1 hq2)

/-- Ordered pairs of elements of `G ⧸ phi` that form a basis over `ZMod 2`. -/
def QuotientBasis (a b : G ⧸ phi) : Prop :=
  LinearIndependent (ZMod 2) ![a, b] ∧
    Submodule.span (ZMod 2) (Set.range ![a, b]) = ⊤

lemma quotientBasis_iff_pairImages (a b : G ⧸ phi) :
    QuotientBasis a b ↔
      LinearIndependent (ZMod 2) ![quotientLin a, quotientLin b] ∧
      Submodule.span (ZMod 2) (Set.range ![quotientLin a, quotientLin b]) = ⊤ := by
  unfold QuotientBasis
  constructor
  · rintro ⟨hli, hsp⟩
    constructor
    · have hli' : LinearIndependent (ZMod 2) (quotientLin ∘ ![a, b]) :=
        (li_linearEquiv_iff quotientLin ![a, b]).mpr hli
      convert hli' using 1
      funext i; fin_cases i <;> rfl
    · have hsp' : Submodule.span (ZMod 2)
          (quotientLin '' Set.range ![a, b]) = ⊤ :=
        (span_quotientLin_iff _).mpr hsp
      have hrange : quotientLin '' Set.range ![a, b] =
          Set.range ![quotientLin a, quotientLin b] := by
        rw [← Set.range_comp]
        congr 1
        funext i; fin_cases i <;> rfl
      rwa [hrange] at hsp'
  · rintro ⟨hli, hsp⟩
    constructor
    · rw [← li_linearEquiv_iff quotientLin ![a, b]]
      convert hli using 1
      funext i; fin_cases i <;> rfl
    · have hsp' : Submodule.span (ZMod 2)
          (quotientLin '' Set.range ![a, b]) = ⊤ := by
        have hrange : quotientLin '' Set.range ![a, b] =
            Set.range ![quotientLin a, quotientLin b] := by
          rw [← Set.range_comp]
          congr 1
          funext i; fin_cases i <;> rfl
        rw [hrange]
        exact hsp
      exact (span_quotientLin_iff _).mp hsp'

lemma quotientBasis_iff_Basis2 (a b : G ⧸ phi) :
    QuotientBasis a b ↔ Basis2 (quotientLin a) (quotientLin b) := by
  rw [quotientBasis_iff_pairImages, li_V2_iff, span_V2_iff]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨h, h⟩

lemma card_quotientBases :
    Nat.card {p : (G ⧸ phi) × (G ⧸ phi) // QuotientBasis p.1 p.2} = 6 := by
  have h := natCard_subtype_congr (α := (G ⧸ phi) × (G ⧸ phi))
    (p := fun p : (G ⧸ phi) × (G ⧸ phi) => QuotientBasis p.1 p.2)
    (q := fun p => Basis2 (quotientLin p.1) (quotientLin p.2))
    (fun p => quotientBasis_iff_Basis2 p.1 p.2)
  rw [h]
  let e : (G ⧸ phi) × (G ⧸ phi) ≃ V2 × V2 :=
    Equiv.prodCongr quotientLin.toEquiv quotientLin.toEquiv
  have h2 : Nat.card {p : (G ⧸ phi) × (G ⧸ phi) //
        Basis2 (quotientLin p.1) (quotientLin p.2)} =
      Nat.card {p : V2 × V2 // Basis2 p.1 p.2} := by
    exact Nat.card_congr (Equiv.subtypeEquiv e (fun p => by simp [e]))
  rw [h2, Nat.card_eq_fintype_card]
  decide

lemma q_eq_zero_iff (g : G) : q g = 0 ↔ g ∈ phi := by
  have hker : AddMonoidHom.ker q = phi := by
    change AddMonoidHom.ker (QuotientAddGroup.mk' phi : G →+ G ⧸ phi) = phi
    exact QuotientAddGroup.ker_mk' (N := phi)
  have hmem : g ∈ AddMonoidHom.ker q ↔ g ∈ phi := by rw [hker]
  exact (AddMonoidHom.mem_ker (f := q)).symm.trans hmem

lemma card_phi : Nat.card phi = 2 := by
  have h := natCard_subtype_congr (α := G)
    (p := fun g => g ∈ phi)
    (q := fun g => g = 0 ∨ g = 2 • x)
    (fun g => phi_eq g)
  change Nat.card {g : G // g ∈ phi} = 2
  rw [h, Nat.card_eq_fintype_card]
  decide

noncomputable def fiberEquivPhi (g0 : G) :
    {g : G // q g = q g0} ≃ phi where
  toFun g := ⟨g.1 - g0, by
    have hsub : q (g.1 - g0) = 0 := by
      rw [map_sub, g.2, sub_self]
    exact (q_eq_zero_iff (g.1 - g0)).mp hsub⟩
  invFun h := ⟨g0 + h.1, by
    have hq : q h.1 = 0 := (q_eq_zero_iff h.1).mpr h.2
    rw [map_add, hq, add_zero]⟩
  left_inv g := by
    apply Subtype.ext
    show g0 + (g.1 - g0) = g.1
    abel
  right_inv h := by
    apply Subtype.ext
    show g0 + h.1 - g0 = h.1
    abel

lemma coset_card (c : G ⧸ phi) :
    Nat.card {g : G // q g = c} = 2 :=
  QuotientAddGroup.induction_on c (fun g0 => by
    change Nat.card {g : G // q g = q g0} = 2
    have h : Nat.card {g : G // q g = q g0} = Nat.card phi :=
      Nat.card_congr (fiberEquivPhi g0)
    rw [h, card_phi])

lemma hom_image_relations (u v : G) (f : G →+ G)
    (hx : f x = u) (hy : f y = v) : 4 • u = 0 ∧ 2 • v = 0 := by
  constructor
  · rw [← hx, ← map_nsmul, four_smul_eq_zero x, map_zero]
  · rw [← hy, ← map_nsmul]
    have h2y : 2 • y = 0 := by decide
    rw [h2y, map_zero]

lemma exists_hom_iff_relations (u v : G) :
    (∃ f : G →+ G, f x = u ∧ f y = v) ↔ 4 • u = 0 ∧ 2 • v = 0 := by
  constructor
  · rintro ⟨f, hx, hy⟩
    exact hom_image_relations u v f hx hy
  · rintro ⟨h4, h2⟩
    exact exists_hom_of_relations u v h4 h2

lemma hom_surjective_of_genPair (f : G →+ G) (u v : G)
    (hx : f x = u) (hy : f y = v) (h : GenPair u v) :
    Function.Surjective f := by
  have hle : AddSubgroup.closure ({u, v} : Set G) ≤ f.range := by
    rw [AddSubgroup.closure_le]
    intro z hz
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact AddMonoidHom.mem_range.mpr ⟨x, hx⟩
    · exact AddMonoidHom.mem_range.mpr ⟨y, hy⟩
  have htop : f.range = ⊤ := by
    apply top_unique
    rw [← h]
    exact hle
  intro g
  have hg : g ∈ f.range := by rw [htop]; exact AddSubgroup.mem_top g
  exact AddMonoidHom.mem_range.mp hg

theorem main :
    (∀ g : G, g ∈ phi ↔ g = 0 ∨ g = 2 • x) ∧
    Module.finrank (ZMod 2) (G ⧸ phi) = 2 ∧
    AddSubgroup.closure ({x, y} : Set G) = ⊤ ∧
    (∀ u : G, AddSubgroup.closure ({u} : Set G) ≠ ⊤) ∧
    (∀ u v : G, GenPair u v ↔ CosetsFormBasis u v) ∧
    (Nat.card {p : G × G // GenPair p.1 p.2} = 24) ∧
    (∀ α : AddAut G, GenPair (α x) (α y)) ∧
    Function.Injective (fun α : AddAut G => (α x, α y)) ∧
    addOrderOf x = 4 ∧
    addOrderOf y = 2 ∧
    GenPair y x ∧
    (¬ ∃ α : AddAut G, α x = y) ∧
    (∀ u v : G, (∃ α : AddAut G, α x = u ∧ α y = v) → 4 • u = 0 ∧ 2 • v = 0) ∧
    (∀ u v : G, 4 • u = 0 → 2 • v = 0 →
        ∃ f : G →+ G, f x = u ∧ f y = v) ∧
    (Nat.card {u : G // addOrderOf u = 4} = 4) ∧
    (∀ u : G, addOrderOf u = 4 →
        Nat.card {v : G // addOrderOf v = 2 ∧ v ≠ 2 • u} = 2) ∧
    (Nat.card {p : G × G // GoodPair p.1 p.2} = 8) ∧
    (∀ p : G × G, (∃ α : AddAut G, α x = p.1 ∧ α y = p.2) ↔ GoodPair p.1 p.2) ∧
    (Nat.card (AddAut G) = 8) ∧
    (Nat.card {p : G × G // GenPair p.1 p.2 ∧ addOrderOf p.1 = 4 ∧ addOrderOf p.2 = 2} = 8) ∧
    (Nat.card {p : G × G // GenPair p.1 p.2 ∧ addOrderOf p.1 = 4 ∧ addOrderOf p.2 = 4} = 8) ∧
    (Nat.card {p : G × G // GenPair p.1 p.2 ∧ addOrderOf p.1 = 2 ∧ addOrderOf p.2 = 4} = 8) ∧
    (∀ p q : G × G, GenPair p.1 p.2 → GenPair q.1 q.2 →
      ((∃ α : AddAut G, α p.1 = q.1 ∧ α p.2 = q.2) ↔
        (addOrderOf p.1 = addOrderOf q.1 ∧ addOrderOf p.2 = addOrderOf q.2))) ∧
    (∀ p : G × G, GenPair p.1 p.2 →
      (addOrderOf p.1 = 4 ∧ addOrderOf p.2 = 2) ∨
      (addOrderOf p.1 = 4 ∧ addOrderOf p.2 = 4) ∨
      (addOrderOf p.1 = 2 ∧ addOrderOf p.2 = 4)) ∧
    (Nat.card {p : (G ⧸ phi) × (G ⧸ phi) // QuotientBasis p.1 p.2} = 6) ∧
    (∀ c : G ⧸ phi, Nat.card {g : G // q g = c} = 2) ∧
    (∀ u v : G, (∃ f : G →+ G, f x = u ∧ f y = v) ↔
      4 • u = 0 ∧ 2 • v = 0) ∧
    (∀ (f : G →+ G) (u v : G), f x = u → f y = v → GenPair u v →
      Function.Surjective f) ∧
    (∀ (α : AddAut G) (g : G), addOrderOf (α g) = addOrderOf g) := by
  refine ⟨phi_eq, finrank_quotient, closure_xy, single_not_top,
    genPair_iff_CosetsFormBasis, card_generatingPairs, aut_genPair,
    pairMap_injective, addOrderOf_x, addOrderOf_y, genPair_yx,
    no_aut_x_to_y, ?_, exists_hom_of_relations, card_order4,
    card_order2_excluding, card_goodPairs, ?_, card_AddAut,
    card_genPair_42, card_genPair_44, card_genPair_24, ?_, ?_,
    card_quotientBases, coset_card, exists_hom_iff_relations,
    hom_surjective_of_genPair, addOrderOf_aut⟩
  · intro u v h
    obtain ⟨α, hx, hy⟩ := h
    exact aut_image_relations u v α hx hy
  · intro p
    exact exists_aut_iff_goodPair p.1 p.2
  · intro p q hp hq
    exact aut_orbit_iff_orders hp hq
  · intro p hp
    exact genPair_order_pattern hp

end Arche.Lessons.EasyPieces.AutomorphismsOfC4C2
