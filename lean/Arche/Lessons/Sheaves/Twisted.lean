import Arche.Lessons.Sheaves.Shared
import Arche.Lessons.Sheaves.Arcs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup

/-! Certificate for `x.top.sheaves.twisted.solution`: the Čech groups of a sheaf on the circle that
changes its sign after one turn, and of the constant sheaf `ℤ_X`. The sets `U_1, U_2, U_3` of the
text have the indices `0, 1, 2`. -/

namespace Arche.Lessons.Sheaves.Twisted
open TopologicalSpace Equiv

variable {X : Type} [TopologicalSpace X] {F : Presheaf X} {U : Fin 3 → Opens X}

/-- The groups `F(U_i)` and `F(U_i ∩ U_j)` are `ℤ`, and all restrictions are the identity except the
one from `U_1` to `U_3 ∩ U_1`, which is the multiplication by `ε`. -/
structure Lines (F : Presheaf X) (U : Fin 3 → Opens X) (ε : ℤ) where
  e : ∀ i, F.sec (U i) ≃+ ℤ
  e12 : F.sec (U 0 ⊓ U 1) ≃+ ℤ
  e23 : F.sec (U 1 ⊓ U 2) ≃+ ℤ
  e31 : F.sec (U 2 ⊓ U 0) ≃+ ℤ
  r1 : ∀ s, e12 (F.res inf_le_left s) = e 0 s
  r2 : ∀ s, e12 (F.res inf_le_right s) = e 1 s
  r3 : ∀ s, e23 (F.res inf_le_left s) = e 1 s
  r4 : ∀ s, e23 (F.res inf_le_right s) = e 2 s
  r5 : ∀ s, e31 (F.res inf_le_left s) = e 2 s
  r6 : ∀ s, e31 (F.res inf_le_right s) = ε * e 0 s

/-! ### Step 1: the complex -/

/-- There are no cochains of degree `2`, since the three sets have no common point. -/
lemma two_eq_zero (hF : F.IsSheaf) (h0 : ∀ x, ¬ ∀ j, x ∈ U j) (c : C F U 2) : c = 0 := by
  ext i
  by_cases h : Function.Injective i
  · refine hF.eq_of_empty (fun x hx => h0 x fun j => ?_) _ _
    obtain ⟨k, rfl⟩ := Finite.surjective_of_injective h j
    exact mem_inter.1 hx k
  · simp only [Function.Injective, not_forall] at h
    obtain ⟨a, b, e, hab⟩ := h
    exact c.2.2 i a b hab e

variable {ε : ℤ} (l : Lines F U ε)

/-- The coordinates `(g_1, g_2, g_3)` of a cochain of degree `0`. -/
def p : C F U 0 →+ ℤ × ℤ × ℤ :=
  AddMonoidHom.mk' (fun c => (l.e 0 (F.res (le_inter_const 0) (c.1 fun _ => 0)),
    l.e 1 (F.res (le_inter_const 1) (c.1 fun _ => 1)),
    l.e 2 (F.res (le_inter_const 2) (c.1 fun _ => 2)))) fun c d => by simp

lemma p_zeroCochain (g : ∀ i, F.sec (U i)) :
    p l (zeroCochain g) = (l.e 0 (g 0), l.e 1 (g 1), l.e 2 (g 2)) := by
  simp [p, zeroCochain]

lemma p_bijective : Function.Bijective (p l) := by
  constructor
  · intro c d h
    obtain ⟨g, rfl⟩ := zeroCochain_surjective c
    obtain ⟨g', rfl⟩ := zeroCochain_surjective d
    simp only [p_zeroCochain, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    congr 1
    funext i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  · rintro ⟨a, b, c⟩
    let g : ∀ i, F.sec (U i) := fun i => (l.e i).symm (![a, b, c] i)
    refine ⟨zeroCochain g, ?_⟩
    simp [p_zeroCochain, g]

/-- The components of a cochain of degree `1` for `U_1 ∩ U_2`, `U_2 ∩ U_3`, `U_3 ∩ U_1`. -/
def q : C F U 1 →+ ℤ × ℤ × ℤ :=
  AddMonoidHom.mk' (fun c => (l.e12 (F.res (le_inter_pair 0 1) (c.1 ![0, 1])),
    l.e23 (F.res (le_inter_pair 1 2) (c.1 ![1, 2])),
    l.e31 (F.res (le_inter_pair 2 0) (c.1 ![2, 0])))) fun c d => by simp

/-- A family of pairs with given components for the three intersections. -/
def fill (a : F.sec (U 0 ⊓ U 1)) (b : F.sec (U 1 ⊓ U 2)) (c : F.sec (U 2 ⊓ U 0)) :
    ∀ i j : Fin 3, F.sec (U i ⊓ U j)
  | 0, 0 => 0
  | 0, 1 => a
  | 0, 2 => -F.res (le_inf inf_le_right inf_le_left) c
  | 1, 0 => -F.res (le_inf inf_le_right inf_le_left) a
  | 1, 1 => 0
  | 1, 2 => b
  | 2, 0 => c
  | 2, 1 => -F.res (le_inf inf_le_right inf_le_left) b
  | 2, 2 => 0

lemma fill_self (a : F.sec (U 0 ⊓ U 1)) (b : F.sec (U 1 ⊓ U 2)) (c : F.sec (U 2 ⊓ U 0)) (i) :
    fill a b c i i = 0 := by
  fin_cases i <;> rfl

lemma fill_symm (a : F.sec (U 0 ⊓ U 1)) (b : F.sec (U 1 ⊓ U 2)) (c : F.sec (U 2 ⊓ U 0)) (i j) :
    fill a b c j i = -F.res (le_inf inf_le_right inf_le_left) (fill a b c i j) := by
  fin_cases i <;> fin_cases j <;> simp [fill]

/-- A family with `f_{ii} = 0` and `f_{ji} = -f_{ij}` is a cocycle, since the only other condition
is one on the empty set. -/
lemma mem_Z1 (hF : F.IsSheaf) (h0 : ∀ x, ¬ ∀ j, x ∈ U j) {f : ∀ i j : Fin 3, F.sec (U i ⊓ U j)}
    (h1 : ∀ i, f i i = 0)
    (h2 : ∀ i j, f j i = -F.res (le_inf inf_le_right inf_le_left) (f i j)) : f ∈ Z1 F U := by
  intro i j k
  by_cases hij : i = j
  · subst hij
    rw [h1, map_zero, zero_add]
  by_cases hjk : j = k
  · subst hjk
    rw [h1, map_zero, add_zero]
  by_cases hik : i = k
  · subst hik
    rw [h1, map_zero, h2 i j, map_neg, F.res_res, add_neg_cancel]
  · refine hF.eq_of_empty (fun x hx => h0 x fun t => ?_) _ _
    have : ∀ i j k t : Fin 3, i ≠ j → j ≠ k → i ≠ k → t = i ∨ t = j ∨ t = k := by decide
    rcases this i j k t hij hjk hik with rfl | rfl | rfl
    exacts [hx.1.1, hx.1.2, hx.2]

lemma q_bijective (hF : F.IsSheaf) (h0 : ∀ x, ¬ ∀ j, x ∈ U j) : Function.Bijective (q l) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨f, hf⟩ := (oneCocycle_bijective F U).2 ⟨c, two_eq_zero hF h0 _⟩
    have hf : (oneCocycle F U f).1 = c := congrArg Subtype.val hf
    have key : ∀ i j, F.res (le_inter_pair i j) (c.1 ![i, j]) = f.1 i j := by
      intro i j
      rw [← hf]
      exact (F.res_res _ _ _).trans (F.res_self le_rfl _)
    have h1 : f.1 0 1 = 0 := by
      rw [← key]; exact (map_eq_zero_iff _ l.e12.injective).1 (congrArg Prod.fst hc)
    have h2 : f.1 1 2 = 0 := by
      rw [← key]; exact (map_eq_zero_iff _ l.e23.injective).1 (congrArg (fun t => t.2.1) hc)
    have h3 : f.1 2 0 = 0 := by
      rw [← key]; exact (map_eq_zero_iff _ l.e31.injective).1 (congrArg (fun t => t.2.2) hc)
    have hs : ∀ i j, f.1 i j = 0 → f.1 j i = 0 := fun i j h => by
      have := Z1.symm f.2 (i := i) (j := j) (V := U j ⊓ U i)
        (le_inf inf_le_right inf_le_left) le_rfl
      rwa [F.res_self, h, map_zero, neg_zero] at this
    have hz : f = 0 := by
      apply Subtype.ext
      funext i j
      fin_cases i <;> fin_cases j
      exacts [Z1.self f.2 0, h1, hs _ _ h3, hs _ _ h1, Z1.self f.2 1, h2, h3, hs _ _ h2,
        Z1.self f.2 2]
    rw [← hf, hz, map_zero]; rfl
  · rintro ⟨a, b, c⟩
    let f := fill (F := F) (U := U) (l.e12.symm a) (l.e23.symm b) (l.e31.symm c)
    have hf : f ∈ Z1 F U := mem_Z1 hF h0 (fill_self _ _ _) (fill_symm _ _ _)
    refine ⟨⟨oneFun f, oneFun_mem hf⟩, ?_⟩
    have key : ∀ i j, F.res (le_inter_pair i j) (oneFun f ![i, j]) = f i j := fun i j =>
      (F.res_res _ _ _).trans (F.res_self le_rfl _)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (congrArg l.e12 (key 0 1)).trans (l.e12.apply_symm_apply a)
    · exact (congrArg l.e23 (key 1 2)).trans (l.e23.apply_symm_apply b)
    · exact (congrArg l.e31 (key 2 0)).trans (l.e31.apply_symm_apply c)

/-- The matrix of `δ`: `(g_1, g_2, g_3) ↦ (g_2 - g_1, g_3 - g_2, ε g_1 - g_3)`. -/
lemma q_δ (c : C F U 0) : q l (δ F U 0 c) =
    ((p l c).2.1 - (p l c).1, (p l c).2.2 - (p l c).2.1, ε * (p l c).1 - (p l c).2.2) := by
  obtain ⟨g, rfl⟩ := zeroCochain_surjective c
  have key : ∀ i j, F.res (le_inter_pair i j) ((δ F U 0 (zeroCochain g)).1 ![i, j])
      = F.res inf_le_right (g j) - F.res inf_le_left (g i) := by
    intro i j
    rw [δ_zeroCochain, map_sub, F.res_res, F.res_res]; rfl
  rw [p_zeroCochain]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (congrArg l.e12 (key 0 1)).trans (by rw [map_sub, l.r1, l.r2])
  · exact (congrArg l.e23 (key 1 2)).trans (by rw [map_sub, l.r3, l.r4])
  · exact (congrArg l.e31 (key 2 0)).trans (by rw [map_sub, l.r5, l.r6])

/-! ### Step 2: kernel and cokernel -/

/-- The sum of the three components. -/
def total : C F U 1 →+ ℤ :=
  AddMonoidHom.mk' (fun c => (q l c).1 + (q l c).2.1 + (q l c).2.2) fun c d => by
    simp only [map_add, Prod.fst_add, Prod.snd_add]; ring

lemma total_surjective (hF : F.IsSheaf) (h0 : ∀ x, ¬ ∀ j, x ∈ U j) :
    Function.Surjective (total l) := fun t => by
  obtain ⟨c, hc⟩ := (q_bijective l hF h0).2 (t, 0, 0)
  exact ⟨c, by simp [total, hc]⟩

/-- The image of `δ`: the triples whose sum is a multiple of `ε - 1`. -/
lemma mem_range (hF : F.IsSheaf) (h0 : ∀ x, ¬ ∀ j, x ∈ U j) (c : C F U 1) :
    c ∈ (δ F U 0).range ↔ ∃ t, total l c = (ε - 1) * t := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨(p l g).1, ?_⟩
    change (q l _).1 + (q l _).2.1 + (q l _).2.2 = _
    rw [q_δ]; ring
  · rintro ⟨t, ht⟩
    -- `g_1 = t`, `g_2 = g_1 + a`, `g_3 = g_2 + b`
    obtain ⟨g, hg⟩ := (p_bijective l).2 (t, t + (q l c).1, t + (q l c).1 + (q l c).2.1)
    refine ⟨g, (q_bijective l hF h0).1 ?_⟩
    rw [q_δ, hg]
    change (q l c).1 + (q l c).2.1 + (q l c).2.2 = _ at ht
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · ring
    · ring
    · linear_combination -ht

/-- `Ȟ^1` from a surjective map with the coboundaries as kernel. -/
lemma H1_equiv {A : Type} [AddCommGroup A] (hF : F.IsSheaf) (h0 : ∀ x, ¬ ∀ j, x ∈ U j)
    (φ : C F U 1 →+ A) (hs : Function.Surjective φ)
    (hk : ∀ c, φ c = 0 ↔ c ∈ (δ F U 0).range) : Nonempty (H F U 1 ≃+ A) := by
  let φ' : (δ F U 1).ker →+ A := φ.comp (δ F U 1).ker.subtype
  have hs' : Function.Surjective φ' := fun a => by
    obtain ⟨c, hc⟩ := hs a
    exact ⟨⟨c, two_eq_zero hF h0 _⟩, hc⟩
  have hk' : (B F U 1).addSubgroupOf (δ F U 1).ker = φ'.ker := by
    ext c; exact (hk c.1).symm
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk').trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ' hs')⟩

/-- The class is the sum modulo `2`. -/
lemma twisted_H1 (l : Lines F U (-1)) (hF : F.IsSheaf) (h0 : ∀ x, ¬ ∀ j, x ∈ U j) :
    Nonempty (H F U 1 ≃+ ZMod 2) := by
  refine H1_equiv hF h0 ((Int.castAddHom (ZMod 2)).comp (total l))
    ((ZMod.intCast_surjective).comp (total_surjective l hF h0)) fun c => ?_
  rw [mem_range l hF h0]
  change ((total l c : ℤ) : ZMod 2) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun ⟨t, ht⟩ => ⟨-t, by push_cast at ht; linarith⟩,
    fun ⟨t, ht⟩ => ⟨-t, by push_cast; linarith⟩⟩

/-- In the kernel `g_1 = g_2 = g_3` and `g_1 = -g_3`, so all are `0`. -/
lemma twisted_H0 (l : Lines F U (-1)) (c : H F U 0) : c = 0 := by
  induction c using QuotientAddGroup.induction_on with
  | H f =>
    have h := q_δ l f.1
    rw [show δ F U 0 f.1 = 0 from f.2, map_zero] at h
    have h1 : (0 : ℤ) = (p l f.1).2.1 - (p l f.1).1 := congrArg Prod.fst h
    have h2 : (0 : ℤ) = (p l f.1).2.2 - (p l f.1).2.1 := congrArg (fun t => t.2.1) h
    have h3 : (0 : ℤ) = -1 * (p l f.1).1 - (p l f.1).2.2 := congrArg (fun t => t.2.2) h
    have : f.1 = 0 := (p_bijective l).1 (by
      rw [map_zero]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith)
    rw [show f = 0 from Subtype.ext this]; rfl

/-- For the sign `1` the kernel consists of the constants. -/
lemma untwisted_H0 (l : Lines F U 1) : Nonempty (H F U 0 ≃+ ℤ) := by
  let φ : (δ F U 0).ker →+ ℤ := (AddMonoidHom.fst ℤ (ℤ × ℤ)).comp ((p l).comp (δ F U 0).ker.subtype)
  have hs : Function.Surjective φ := fun t => by
    obtain ⟨c, hc⟩ := (p_bijective l).2 (t, t, t)
    have hφ : (p l c).1 = t := by rw [hc]
    refine ⟨⟨c, ?_⟩, hφ⟩
    obtain ⟨g, rfl⟩ := zeroCochain_surjective c
    rw [p_zeroCochain] at hc
    have h1 : l.e 0 (g 0) = t := congrArg Prod.fst hc
    have h2 : l.e 1 (g 1) = t := congrArg (fun t => t.2.1) hc
    have h3 : l.e 2 (g 2) = t := congrArg (fun t => t.2.2) hc
    have a1 : F.res inf_le_left (g 0) = F.res inf_le_right (g 1) :=
      l.e12.injective (by rw [l.r1, l.r2, h1, h2])
    have a2 : F.res inf_le_left (g 1) = F.res inf_le_right (g 2) :=
      l.e23.injective (by rw [l.r3, l.r4, h2, h3])
    have a3 : F.res inf_le_left (g 2) = F.res inf_le_right (g 0) :=
      l.e31.injective (by rw [l.r5, l.r6, h3, h1, one_mul])
    have sw : ∀ i j, F.res (inf_le_left : U i ⊓ U j ≤ U i) (g i) = F.res inf_le_right (g j) →
        F.res (inf_le_left : U j ⊓ U i ≤ U j) (g j) = F.res inf_le_right (g i) := by
      intro i j h
      have := congrArg (F.res (le_inf inf_le_right inf_le_left : U j ⊓ U i ≤ U i ⊓ U j)) h
      rw [F.res_res, F.res_res] at this
      exact this.symm
    refine (δ_zeroCochain_eq_zero_iff g).2 fun i j => ?_
    fin_cases i <;> fin_cases j
    exacts [rfl, a1, sw _ _ a3, sw _ _ a1, rfl, a2, a3, sw _ _ a2, rfl]
  have hk : (B F U 0).addSubgroupOf (δ F U 0).ker = φ.ker := by
    rw [← B_zero, eq_comm, AddMonoidHom.ker_eq_bot_iff, injective_iff_map_eq_zero]
    intro f hf
    have hf : (p l f.1).1 = 0 := hf
    have h := q_δ l f.1
    rw [show δ F U 0 f.1 = 0 from f.2, map_zero] at h
    have h1 : (0 : ℤ) = (p l f.1).2.1 - (p l f.1).1 := congrArg Prod.fst h
    have h2 : (0 : ℤ) = (p l f.1).2.2 - (p l f.1).2.1 := congrArg (fun t => t.2.1) h
    exact Subtype.ext ((p_bijective l).1 (by
      rw [AddSubgroup.coe_zero, map_zero]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith))
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)⟩

/-- For the sign `1` the image is given by the sum `0`. -/
lemma untwisted_H1 (l : Lines F U 1) (hF : F.IsSheaf) (h0 : ∀ x, ¬ ∀ j, x ∈ U j) :
    Nonempty (H F U 1 ≃+ ℤ) :=
  H1_equiv hF h0 (total l) (total_surjective l hF h0) fun c => by
    rw [mem_range l hF h0]; simp

/-! ### The two sheaves -/

/-- Functions `f` on `V` such that `f · s_i` is locally constant on `V ∩ U_i` for all `i`, with
functions `s_i` of values `±1`. -/
def signed (s : Fin 3 → X → ℤ) (U : Fin 3 → Opens X) : LocalCondition X ℤ where
  good V :=
    { carrier := {f | ∀ i, IsLocallyConstant fun x : (V ⊓ U i : Opens X) =>
        f ⟨x.1, x.2.1⟩ * s i x.1}
      zero_mem' := fun i => by
        simp only [Pi.zero_apply, zero_mul]
        exact IsLocallyConstant.const (0 : ℤ)
      add_mem' := fun {f g} hf hg i => by
        simp only [Pi.add_apply, add_mul]
        exact IsLocallyConstant.add (hf i) (hg i)
      neg_mem' := fun {f} hf i => by
        simp only [Pi.neg_apply, neg_mul]
        exact IsLocallyConstant.neg (hf i) }
  res {V W} h f hf i := IsLocallyConstant.comp_continuous
    (f := fun x : (W ⊓ U i : Opens X) => (⟨x.1, h x.2.1, x.2.2⟩ : (V ⊓ U i : Opens X))) (hf i)
    (continuous_subtypeVal.subtype_mk _)
  loc {V f} H i := by
    refine (constantCondition X ℤ).loc fun x hx => ?_
    obtain ⟨W, hW, h, hf⟩ := H x hx.1
    exact ⟨W ⊓ U i, ⟨hW, hx.2⟩, inf_le_inf_right _ h, hf i⟩

/-- Over a connected set `V ⊆ U_i` such a function is `c · s_i` with one number `c`. -/
lemma exists_coord {s : Fin 3 → X → ℤ} (hs : ∀ i x, s i x * s i x = 1) {V : Opens X}
    (hV : IsConnected (V : Set X)) (i : Fin 3) (hi : V ≤ U i)
    (ht : ∀ j, ∃ t : ℤ, ∀ x ∈ V ⊓ U j, s j x = t * s i x) :
    ∃ e : (functions (signed s U)).sec V ≃+ ℤ, ∀ f x, e f = f.1 x * s i x.1 := by
  obtain ⟨x₀, hx₀⟩ := hV.1
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hV.2
  have hc : ∀ (f : (functions (signed s U)).sec V) (x y : V),
      f.1 x * s i x.1 = f.1 y * s i y.1 := by
    intro f x y
    have h : IsLocallyConstant fun x : V => f.1 x * s i x.1 :=
      IsLocallyConstant.comp_continuous
        (f := fun x : V => (⟨x.1, x.2, hi x.2⟩ : (V ⊓ U i : Opens X))) (f.2 i)
        (continuous_subtypeVal.subtype_mk _)
    exact h.apply_eq_of_preconnectedSpace x y
  let φ : (functions (signed s U)).sec V →+ ℤ :=
    AddMonoidHom.mk' (fun f => f.1 ⟨x₀, hx₀⟩ * s i x₀) fun f g => add_mul _ _ _
  have hφ : Function.Bijective φ := by
    constructor
    · intro f g h
      apply Subtype.ext
      funext x
      have h1 : f.1 x * s i x.1 = g.1 x * s i x.1 :=
        (hc f x ⟨x₀, hx₀⟩).trans (h.trans (hc g ⟨x₀, hx₀⟩ x))
      have h2 := congrArg (· * s i x.1) h1
      simpa only [mul_assoc, hs, mul_one] using h2
    · intro c
      refine ⟨⟨fun x => c * s i x.1, fun j => ?_⟩, ?_⟩
      · obtain ⟨t, ht⟩ := ht j
        convert IsLocallyConstant.const (X := (V ⊓ U j : Opens X)) (c * t) using 1
        funext x
        rw [ht x.1 x.2, Function.const_apply]
        linear_combination c * t * hs i x.1
      · change c * s i x₀ * s i x₀ = c
        rw [mul_assoc, hs, mul_one]
  exact ⟨AddEquiv.ofBijective φ hφ, fun f x => hc f _ x⟩

/-- The three sets are arcs that meet in pairs in arcs and have no common point; all that is used of
an arc is that it is connected (and not empty). -/
structure Arcs3 (U : Fin 3 → Opens X) : Prop where
  cover : ⨆ i, U i = ⊤
  one : ∀ i, IsConnected (U i : Set X)
  two : ∀ i j, i ≠ j → IsConnected ((U i ⊓ U j : Opens X) : Set X)
  three : ∀ x, ¬ ∀ j, x ∈ U j

/-- Sheaves with the restrictions of the text exist for `ε = 1` and for `ε = -1`. -/
lemma exists_lines (hU : Arcs3 U) (s : Fin 3 → X → ℤ) (ε : ℤ) (hs : ∀ i x, s i x * s i x = 1)
    (h01 : ∀ x, x ∈ U 0 → x ∈ U 1 → s 1 x = s 0 x) (h12 : ∀ x, x ∈ U 1 → x ∈ U 2 → s 2 x = s 1 x)
    (h20 : ∀ x, x ∈ U 2 → x ∈ U 0 → s 0 x = ε * s 2 x) (hε : ε * ε = 1) :
    Nonempty (Lines (functions (signed s U)) U ε) := by
  have all : ∀ i j, ∃ t : ℤ, ∀ x, x ∈ U i → x ∈ U j → s j x = t * s i x := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, fun x _ _ => (one_mul _).symm⟩
    · exact ⟨1, fun x a b => (h01 x a b).trans (one_mul _).symm⟩
    · exact ⟨ε, fun x a b => by
        change s 2 x = ε * s 0 x
        rw [h20 x b a, ← mul_assoc, hε, one_mul]⟩
    · exact ⟨1, fun x a b => (h01 x b a).symm.trans (one_mul _).symm⟩
    · exact ⟨1, fun x _ _ => (one_mul _).symm⟩
    · exact ⟨1, fun x a b => (h12 x a b).trans (one_mul _).symm⟩
    · exact ⟨ε, fun x a b => h20 x a b⟩
    · exact ⟨1, fun x a b => (h12 x b a).symm.trans (one_mul _).symm⟩
    · exact ⟨1, fun x _ _ => (one_mul _).symm⟩
  have ex : ∀ (V : Opens X) (i), V ≤ U i → IsConnected (V : Set X) →
      ∃ e : (functions (signed s U)).sec V ≃+ ℤ, ∀ f x, e f = f.1 x * s i x.1 := by
    intro V i hi hV
    refine exists_coord hs hV i hi fun j => ?_
    obtain ⟨t, ht⟩ := all i j
    exact ⟨t, fun x hx => ht x (hi hx.1) hx.2⟩
  choose e he using fun i => ex (U i) i le_rfl (hU.one i)
  obtain ⟨e12, h12'⟩ := ex (U 0 ⊓ U 1) 0 inf_le_left (hU.two 0 1 (by decide))
  obtain ⟨e23, h23'⟩ := ex (U 1 ⊓ U 2) 1 inf_le_left (hU.two 1 2 (by decide))
  obtain ⟨e31, h31'⟩ := ex (U 2 ⊓ U 0) 2 inf_le_left (hU.two 2 0 (by decide))
  obtain ⟨x, hx⟩ := (hU.two 0 1 (by decide)).1
  obtain ⟨y, hy⟩ := (hU.two 1 2 (by decide)).1
  obtain ⟨z, hz⟩ := (hU.two 2 0 (by decide)).1
  refine ⟨⟨e, e12, e23, e31, fun f => ?_, fun f => ?_, fun f => ?_, fun f => ?_, fun f => ?_,
    fun f => ?_⟩⟩
  · rw [h12' _ ⟨x, hx⟩, he 0 f ⟨x, hx.1⟩]; rfl
  · rw [h12' _ ⟨x, hx⟩, he 1 f ⟨x, hx.2⟩, h01 x hx.1 hx.2]; rfl
  · rw [h23' _ ⟨y, hy⟩, he 1 f ⟨y, hy.1⟩]; rfl
  · rw [h23' _ ⟨y, hy⟩, he 2 f ⟨y, hy.2⟩, h12 y hy.1 hy.2]; rfl
  · rw [h31' _ ⟨z, hz⟩, he 2 f ⟨z, hz.1⟩]; rfl
  · rw [h31' _ ⟨z, hz⟩, he 0 f ⟨z, hz.2⟩, h20 z hz.1 hz.2]
    change f.1 ⟨z, hz.2⟩ * s 2 z = ε * (f.1 ⟨z, hz.2⟩ * (ε * s 2 z))
    linear_combination (-(f.1 ⟨z, hz.2⟩ * s 2 z)) * hε

open Classical in
/-- A sheaf with the sign `-1`: `s_1 = s_2 = 1`, and `s_3` is `-1` on `U_3 ∩ U_1`, `1` elsewhere. -/
lemma exists_twisted (hU : Arcs3 U) :
    ∃ F : Presheaf X, F.IsSheaf ∧ Nonempty (Lines F U (-1)) := by
  refine ⟨_, functions_isSheaf _, exists_lines hU
    ![fun _ => 1, fun _ => 1, fun x => if x ∈ U 0 then -1 else 1] (-1) ?_ ?_ ?_ ?_ (by norm_num)⟩
  · intro i x
    fin_cases i
    · rfl
    · rfl
    · change (if x ∈ U 0 then (-1 : ℤ) else 1) * (if x ∈ U 0 then (-1 : ℤ) else 1) = 1
      split_ifs <;> norm_num
  · intro x _ _; rfl
  · intro x h1 h2
    have : x ∉ U 0 := fun h0 => hU.three x fun j => by fin_cases j; exacts [h0, h1, h2]
    simp [this]
  · intro x _ h0
    simp [h0]

/-- The constant sheaf `ℤ_X` has the sign `1`. -/
lemma constant_lines (hU : Arcs3 U) : Nonempty (Lines (constantSheaf X ℤ) U 1) := by
  have ex : ∀ (V : Opens X), IsConnected (V : Set X) →
      ∃ e : (constantSheaf X ℤ).sec V ≃+ ℤ, ∀ f x, e f = f.1 x := by
    intro V hV
    obtain ⟨x₀, hx₀⟩ := hV.1
    have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hV.2
    have hc : ∀ (f : (constantSheaf X ℤ).sec V) (x y : V), f.1 x = f.1 y := fun f x y =>
      IsLocallyConstant.apply_eq_of_preconnectedSpace f.2 x y
    let φ : (constantSheaf X ℤ).sec V →+ ℤ :=
      AddMonoidHom.mk' (fun f => f.1 ⟨x₀, hx₀⟩) fun f g => rfl
    have hφ : Function.Bijective φ :=
      ⟨fun f g h => Subtype.ext (funext fun x => (hc f x _).trans (h.trans (hc g _ x))),
        fun c => ⟨⟨fun _ => c, IsLocallyConstant.const c⟩, rfl⟩⟩
    exact ⟨AddEquiv.ofBijective φ hφ, fun f x => hc f _ x⟩
  choose e he using fun i => ex (U i) (hU.one i)
  obtain ⟨e12, h12'⟩ := ex (U 0 ⊓ U 1) (hU.two 0 1 (by decide))
  obtain ⟨e23, h23'⟩ := ex (U 1 ⊓ U 2) (hU.two 1 2 (by decide))
  obtain ⟨e31, h31'⟩ := ex (U 2 ⊓ U 0) (hU.two 2 0 (by decide))
  obtain ⟨x, hx⟩ := (hU.two 0 1 (by decide)).1
  obtain ⟨y, hy⟩ := (hU.two 1 2 (by decide)).1
  obtain ⟨z, hz⟩ := (hU.two 2 0 (by decide)).1
  refine ⟨⟨e, e12, e23, e31, fun f => ?_, fun f => ?_, fun f => ?_, fun f => ?_, fun f => ?_,
    fun f => ?_⟩⟩
  · rw [h12' _ ⟨x, hx⟩, he 0 f ⟨x, hx.1⟩]; rfl
  · rw [h12' _ ⟨x, hx⟩, he 1 f ⟨x, hx.2⟩]; rfl
  · rw [h23' _ ⟨y, hy⟩, he 1 f ⟨y, hy.1⟩]; rfl
  · rw [h23' _ ⟨y, hy⟩, he 2 f ⟨y, hy.2⟩]; rfl
  · rw [h31' _ ⟨z, hz⟩, he 2 f ⟨z, hz.1⟩]; rfl
  · rw [h31' _ ⟨z, hz⟩, he 0 f ⟨z, hz.2⟩, one_mul]; rfl

/-- The circle has such a cover. -/
lemma circle_arcs : Arcs3 Arcs.arc where
  cover := Arcs.arc_cover
  one i := by
    obtain ⟨z, hz⟩ := Arcs.exists_opposite (i + 1)
    have h : (inter Arcs.arc (fun _ : Fin 1 => i) : Set Circle) = Arcs.arc i :=
      congrArg _ (le_antisymm (inter_le _ _ 0) (le_inter_const i))
    exact ⟨⟨z, hz i (by clear hz h; revert i; decide)⟩, h ▸ Arcs.arc_preconnected _ one_pos⟩
  two i j hij := by
    obtain ⟨c, hi, hj⟩ : ∃ c, i ≠ c ∧ j ≠ c := by revert i j; decide
    obtain ⟨z, hz⟩ := Arcs.exists_opposite c
    have h : (inter Arcs.arc ![i, j] : Set Circle) = (Arcs.arc i ⊓ Arcs.arc j : Opens Circle) :=
      congrArg (fun V : Opens Circle => (V : Set Circle))
        (le_antisymm (le_inf (inter_le _ _ 0) (inter_le _ _ 1)) (le_inter_pair i j))
    exact ⟨⟨z, hz i hi, hz j hj⟩, h ▸ Arcs.arc_preconnected _ two_pos⟩
  three := Arcs.arc_triple

/-- Certifies `x.top.sheaves.twisted.solution`: let the circle be covered by three arcs that meet in
pairs in arcs and have no common point. For every sheaf `F` whose groups over the `U_i` and
`U_i ∩ U_j` are `ℤ`, with all restrictions the identity except the one from `U_1` to `U_3 ∩ U_1`,
which is `-1`, the complex is the one of the text, there are no cochains of degree `2`,
`Ȟ^0 = 0` and `Ȟ^1 ≅ ℤ/2`. For `ℤ_X` both groups are `ℤ`. Such covers and such sheaves exist. -/
theorem certify :
    (∀ U : Fin 3 → Opens Circle, Arcs3 U →
      (∀ F : Presheaf Circle, F.IsSheaf → Lines F U (-1) →
        (∀ c : C F U 2, c = 0) ∧
        (∃ (p : C F U 0 ≃+ ℤ × ℤ × ℤ) (q : C F U 1 ≃+ ℤ × ℤ × ℤ), ∀ g₁ g₂ g₃ : ℤ,
          q (δ F U 0 (p.symm (g₁, g₂, g₃))) = (g₂ - g₁, g₃ - g₂, -g₁ - g₃)) ∧
        (∀ c : H F U 0, c = 0) ∧ Nonempty (H F U 1 ≃+ ZMod 2)) ∧
      (∃ F : Presheaf Circle, F.IsSheaf ∧ Nonempty (Lines F U (-1))) ∧
      Nonempty (H (constantSheaf Circle ℤ) U 0 ≃+ ℤ) ∧
      Nonempty (H (constantSheaf Circle ℤ) U 1 ≃+ ℤ)) ∧
    ∃ U : Fin 3 → Opens Circle, Arcs3 U := by
  refine ⟨fun U hU => ⟨fun F hF l => ⟨two_eq_zero hF hU.three, ?_, twisted_H0 l,
    twisted_H1 l hF hU.three⟩, exists_twisted hU, ?_⟩, Arcs.arc, circle_arcs⟩
  · refine ⟨AddEquiv.ofBijective _ (p_bijective l), AddEquiv.ofBijective _
      (q_bijective l hF hU.three), fun g₁ g₂ g₃ => (q_δ l _).trans ?_⟩
    have h : p l ((AddEquiv.ofBijective _ (p_bijective l)).symm (g₁, g₂, g₃)) = (g₁, g₂, g₃) :=
      (AddEquiv.ofBijective _ (p_bijective l)).apply_symm_apply _
    rw [h]
    simp
  · obtain ⟨l⟩ := constant_lines hU
    exact ⟨untwisted_H0 l, untwisted_H1 l (functions_isSheaf _) hU.three⟩

end Arche.Lessons.Sheaves.Twisted
