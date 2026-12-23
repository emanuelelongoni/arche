import Arche.Lessons.SimplicialCohomology.Pairs

/-! The cup product for a choice of directions, the formula for its coboundary, and the product
of classes. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.CupFormula
open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared Pairs
open scoped TensorProduct

variable {R : Type} [CommRing R] {V : Type} [Finite V] [DecidableEq V]

/-- A direction for each edge of `K` such that the vertices of each simplex are totally ordered.
`lt a b` means that the edge goes from `a` to `b`. A total order of all vertices is not needed. -/
structure Directions (K : Complex V) where
  lt : V → V → Prop
  asymm : ∀ s ∈ K.faces, ∀ a ∈ s, ∀ b ∈ s, lt a b → ¬ lt b a
  trans : ∀ s ∈ K.faces, ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, lt a b → lt b c → lt a c
  total : ∀ s ∈ K.faces, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → lt a b ∨ lt b a

variable {K : Complex V}

/-- For example the directions that come from a total order of all vertices. -/
def ofOrder {V : Type} [Finite V] [LinearOrder V] (K : Complex V) : Directions K :=
  ⟨(· < ·), fun _ _ _ _ _ _ h => h.asymm, fun _ _ _ _ _ _ _ _ h g => h.trans g,
    fun _ _ _ _ _ _ h => lt_or_gt_of_ne h⟩

namespace Directions
variable (o : Directions K)

lemma nodup {l : List V} (hK : l.toFinset ∈ K.faces) (h : l.Pairwise o.lt) : l.Nodup :=
  h.imp_of_mem fun {a b} ha hb g e => by
    subst e
    exact o.asymm _ hK a (List.mem_toFinset.mpr ha) a (List.mem_toFinset.mpr ha) g g

lemma insert (a : V) (l : List V) (hK : (a :: l).toFinset ∈ K.faces) (hn : (a :: l).Nodup)
    (h : l.Pairwise o.lt) : ∃ t : List V, t.Perm (a :: l) ∧ t.Pairwise o.lt := by
  have mem : ∀ x ∈ a :: l, x ∈ (a :: l).toFinset := fun x hx => List.mem_toFinset.mpr hx
  induction l with
  | nil => exact ⟨[a], List.Perm.refl _, by simp⟩
  | cons b l ih =>
    have hb := List.pairwise_cons.mp h
    rcases o.total _ hK a (mem _ (by simp)) b (mem _ (by simp))
      (fun e => by simp [e] at hn) with g | g
    · refine ⟨a :: b :: l, List.Perm.refl _, List.pairwise_cons.mpr ⟨fun x hx => ?_, h⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact g
      · exact o.trans _ hK a (mem _ (by simp)) b (mem _ (by simp)) x (mem _ (by simp [hx'])) g
          (hb.1 x hx')
    · have sub : (a :: l).toFinset ⊆ (a :: b :: l).toFinset := by
        intro x; simp only [List.mem_toFinset, List.mem_cons]; tauto
      obtain ⟨t, p, q⟩ := ih (K.down hK sub) (by simp at hn ⊢; tauto) hb.2
        (fun x hx => List.mem_toFinset.mpr hx)
      refine ⟨b :: t, (p.cons b).trans (List.Perm.swap _ _ _), List.pairwise_cons.mpr
        ⟨fun x hx => ?_, q⟩⟩
      rcases List.mem_cons.mp (p.mem_iff.mp hx) with rfl | hx'
      · exact g
      · exact hb.1 x hx'

lemma sort (l : List V) (hK : l.toFinset ∈ K.faces) (hn : l.Nodup) :
    ∃ t : List V, t.Perm l ∧ t.Pairwise o.lt := by
  induction l with
  | nil => exact ⟨[], List.Perm.refl _, List.Pairwise.nil⟩
  | cons a l ih =>
    obtain ⟨t, p, q⟩ := ih (K.down hK (by simp)) (List.nodup_cons.mp hn).2
    have e : (a :: t).toFinset = (a :: l).toFinset := List.toFinset_eq_of_perm _ _ (p.cons a)
    obtain ⟨u, p', q'⟩ := o.insert a t (e ▸ hK) ((p.cons a).nodup_iff.mpr hn) q
    exact ⟨u, p'.trans (p.cons a), q'⟩

lemma ordered (s : {s : Finset V // s ∈ K.faces}) :
    ∃ t : List V, t.toFinset = s.val ∧ t.Pairwise o.lt := by
  obtain ⟨t, p, q⟩ := o.sort s.val.toList (by simp) s.val.nodup_toList
  exact ⟨t, (List.toFinset_eq_of_perm _ _ p).trans (by simp), q⟩

/-- The vertices of a simplex in the order of the directions. -/
def ord (s : {s : Finset V // s ∈ K.faces}) : List V := (o.ordered s).choose
lemma ord_set (s : {s : Finset V // s ∈ K.faces}) : (o.ord s).toFinset = s.val :=
  (o.ordered s).choose_spec.1
lemma ord_lt (s : {s : Finset V // s ∈ K.faces}) : (o.ord s).Pairwise o.lt :=
  (o.ordered s).choose_spec.2

/-- There is only one order. -/
lemma ord_eq {l : List V} (hK : l.toFinset ∈ K.faces) (h : l.Pairwise o.lt) :
    o.ord ⟨l.toFinset, hK⟩ = l := by
  have e := o.ord_set ⟨l.toFinset, hK⟩
  have n := o.nodup (by rw [e]; exact hK) (o.ord_lt ⟨l.toFinset, hK⟩)
  refine List.Perm.eq_of_pairwise (fun a b ha hb p q => ?_) (o.ord_lt ⟨l.toFinset, hK⟩) h
    ((List.perm_ext_iff_of_nodup n (o.nodup hK h)).mpr fun a => ?_)
  · exact (o.asymm _ hK a (by
      have := List.mem_toFinset.mpr ha; rwa [e] at this) b
      (List.mem_toFinset.mpr hb) p q).elim
  · rw [← List.mem_toFinset, e, List.mem_toFinset]

lemma basis (R : Type) [CommRing R] (n : ℕ) :
    ∃ b : Module.Basis {s : Finset V // s ∈ K.faces ∧ s.card = n+1} R ((chains R K).X n),
      ∀ s, b s = sx R (o.ord ⟨s.val, s.property.1⟩)
        (by rw [← List.toFinset_card_of_nodup (o.nodup (by rw [o.ord_set]; exact s.property.1)
          (o.ord_lt _)), o.ord_set]; exact s.property.2)
        (by rw [o.ord_set]; exact s.property.1) :=
  sxBasis _ (fun s => o.nodup (by rw [o.ord_set]; exact s.property.1) (o.ord_lt _)) _ _
    (fun i j h => Subtype.ext (by simpa [o.ord_set] using h))
    (fun s h g => ⟨⟨s, h, g⟩, o.ord_set _⟩)

/-- Two linear maps agree if they agree on the simplices in the order of the directions. -/
lemma ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M] {f g : (chains R K).X n →ₗ[R] M}
    (h : ∀ (l : List V) (hl : l.length = n+1) (hK : l.toFinset ∈ K.faces), l.Pairwise o.lt →
      f (sx R l hl hK) = g (sx R l hl hK)) : f = g := by
  obtain ⟨b, hb⟩ := o.basis R n
  exact b.ext fun s => by rw [hb]; exact h _ _ _ (o.ord_lt _)

variable (R) in
/-- `Δ`, the sum of the pairs of a front and a back part of a simplex. -/
def Δ (n : ℕ) : (chains R K).X n →ₗ[R] E R V ⊗[R] E R V :=
  (o.basis R n).choose.constr R fun s => split R (o.ord ⟨s.val, s.property.1⟩)

lemma Δ_sx {n : ℕ} (l : List V) (hl : l.length = n+1) (hK : l.toFinset ∈ K.faces)
    (h : l.Pairwise o.lt) : o.Δ R n (sx R l hl hK) = split R l := by
  have hb := (o.basis R n).choose_spec
  let s : {s : Finset V // s ∈ K.faces ∧ s.card = n+1} :=
    ⟨l.toFinset, hK, (List.toFinset_card_of_nodup (o.nodup hK h)).trans hl⟩
  have e : sx R l hl hK = (o.basis R n).choose s := by
    rw [hb]; exact Subtype.ext (congrArg (word R) (o.ord_eq hK h).symm)
  rw [e, Δ, Module.Basis.constr_basis, o.ord_eq hK h]
end Directions

/-- A projection of the exterior algebra onto the chains of degree `n`. -/
lemma exists_proj (R : Type) [CommRing R] (K : Complex V) (n : ℕ) :
    ∃ P : E R V →ₗ[R] (chains R K).X n, (∀ x, P x.val = x) ∧
      ∀ l : List V, l.length ≠ n+1 → P (word R l) = 0 := by
  classical
  obtain ⟨o, ho⟩ : ∃ o : LinearOrder V, o.toDecidableEq = ‹DecidableEq V› := by
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    exact ⟨LinearOrder.lift' e e.injective, Subsingleton.elim _ _⟩
  subst ho
  let P : E R V →ₗ[R] (chains R K).X n := (Chains.basis R).constr R fun s =>
    if h : s ∈ K.faces ∧ s.card = n+1 then ⟨Chains.basis R s, by
      have := basis_mem R h.1; rwa [h.2] at this⟩ else 0
  have hP : ∀ s, P (Chains.basis R s) = _ := (Chains.basis R).constr_basis R _
  refine ⟨P, fun x => ?_, fun l hl => ?_⟩
  · refine LinearMap.congr_fun (f := P.comp (C R K (n+1)).subtype) (g := LinearMap.id)
      ((faceBasis R K (n+1)).ext fun s => ?_) x
    change P (faceBasis R K (n+1) s).val = _
    rw [faceBasis_val]
    exact (hP _).trans ((dite_eq_left s.property).trans
      (Subtype.ext (faceBasis_val R K _ s).symm))
  · by_cases hn : l.Nodup
    · have z : P (Chains.basis R l.toFinset) = 0 := by
        rw [hP]
        exact dite_eq_right fun h => hl ((List.toFinset_card_of_nodup hn).symm.trans h.2)
      rcases oriented R hn with e | e
      · rw [e, z]
      · rw [e, map_neg, z, neg_zero]
    · rw [word_zero R hn, map_zero]

/-- The projection. It extends cochains by 0. -/
def proj (R : Type) [CommRing R] (K : Complex V) (n : ℕ) : E R V →ₗ[R] (chains R K).X n :=
  (exists_proj R K n).choose
lemma proj_val {n : ℕ} (x : (chains R K).X n) : proj R K n x.val = x :=
  (exists_proj R K n).choose_spec.1 x
lemma proj_mem {n : ℕ} {x : E R V} (hx : x ∈ C R K (n+1)) : proj R K n x = ⟨x, hx⟩ :=
  proj_val (⟨x, hx⟩ : (chains R K).X n)
lemma proj_word {n : ℕ} (l : List V) (h : l.length ≠ n+1) : proj R K n (word R l) = 0 :=
  (exists_proj R K n).choose_spec.2 l h
lemma proj_other {n k : ℕ} (h : k ≠ n+1) {x : E R V} (hx : x ∈ C R K k) : proj R K n x = 0 :=
  chain_ind (proj R K n) 0 (fun l hl _ => proj_word l (hl ▸ h)) hx

lemma sub_face {l u : List V} (h : u.Sublist l) (hK : l.toFinset ∈ K.faces) :
    u.toFinset ∈ K.faces :=
  K.down hK fun _ hx => List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp hx))

lemma split_mem {n : ℕ} (l : List V) (hl : l.length = n+1) (hK : l.toFinset ∈ K.faces) :
    split R l ∈ T R K n := by
  rw [split_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hp := Finset.mem_range.mp hp
  refine T_gen (p := p) (q := n-p) (by omega) ?_ ?_
  · have := gen R (sub_face (List.take_sublist (p+1) l) hK)
    rwa [show (l.take (p+1)).length = p+1 by rw [List.length_take]; omega] at this
  · have := gen R (sub_face (List.drop_sublist p l) hK)
    rwa [show (l.drop p).length = n-p+1 by rw [List.length_drop]; omega] at this

/-- Step 2. `Δ` is a chain map. -/
def Directions.Δhom (o : Directions K) (R : Type) [CommRing R] : Cx.Hom (chains R K) (D R K) where
  f n := (o.Δ R n).codRestrict (T R K n) fun x => by
    obtain ⟨b, hb⟩ := o.basis R n
    have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
    refine (Submodule.span_le (p := (T R K n).comap (o.Δ R n))).mpr ?_ hx
    rintro _ ⟨s, rfl⟩
    rw [hb]
    change o.Δ R n _ ∈ T R K n
    rw [o.Δ_sx _ _ _ (o.ord_lt _)]
    exact split_mem _ (by
      rw [← List.toFinset_card_of_nodup (o.nodup (by rw [o.ord_set]; exact s.property.1)
          (o.ord_lt _)), o.ord_set]; exact s.property.2) (by rw [o.ord_set]; exact s.property.1)
  comm n x := by
    apply Subtype.ext
    refine LinearMap.congr_fun (f := (dd R V).comp (o.Δ R (n+1)))
      (g := (o.Δ R n).comp ((chains R K).bd n)) (o.ext fun l hl hK h => ?_) x
    change dd R V (o.Δ R (n+1) _) = o.Δ R n ((chains R K).bd n _)
    rw [o.Δ_sx l hl hK h, dd_split]
    -- `Δ` is only known on ordered lists. The faces of an ordered list are ordered.
    have b : d R (word R l) = ((chains R K).bd n (sx R l hl hK)).val :=
      (bd_val (K := K) n (sx R l hl hK)).symm
    have e : (chains R K).bd n (sx R l hl hK) = alt (fun u => proj R K n (word R u)) l := by
      rw [← alt_map, ← d_alt, b, proj_val]
    rw [e, alt_map]
    refine alt_congr l fun u hu hl' => ?_
    have hw := proj_val (sx R u (n := n) (by omega) (sub_face hu hK))
    rw [sx_val] at hw
    rw [hw, o.Δ_sx _ _ _ (h.sublist hu)]

/-- `f ⊗ g` as a linear function on the pairs, 0 on the pairs of other degrees. -/
def pr {p q : ℕ} (f : (chains R K).Co p) (g : (chains R K).Co q) : E R V ⊗[R] E R V →ₗ[R] R :=
  (LinearMap.mul' R R).comp
    (TensorProduct.map (f.comp (proj R K p)) (g.comp (proj R K q)))
lemma pr_tmul {p q : ℕ} (f : (chains R K).Co p) (g : (chains R K).Co q) (x y : E R V) :
    pr f g (x ⊗ₜ y) = f (proj R K p x) * g (proj R K q y) := rfl

lemma pr_zero_left {p q : ℕ} (g : (chains R K).Co q) : pr (0 : (chains R K).Co p) g = 0 := by
  ext x y; simp [pr]
lemma pr_zero_right {p q : ℕ} (f : (chains R K).Co p) : pr f (0 : (chains R K).Co q) = 0 := by
  ext x y; simp [pr]

/-- The formula for the coboundary, for all pairs at once. -/
lemma pr_dd {p q n : ℕ} (f : (chains R K).Co p) (g : (chains R K).Co q)
    {t : E R V ⊗[R] E R V} (ht : t ∈ T R K n) :
    pr f g (dd R V t) =
      pr ((chains R K).δ p f) g t + (-1 : R)^p * pr f ((chains R K).δ q g) t := by
  have key : ∀ {p k : ℕ} (f : (chains R K).Co p) {x : E R V}, x ∈ C R K (k+1) →
      f (proj R K p (bt R V x)) = (chains R K).δ p f (proj R K (p+1) x) := by
    intro p k f x hx
    by_cases h : k = p+1
    · subst h
      have hb : bt R V x = ((chains R K).bd p ⟨x, hx⟩).val :=
        (bt_chain hx).trans (bd_val (K := K) p ⟨x, hx⟩).symm
      rw [hb, proj_val, proj_mem hx]; rfl
    · rw [proj_other (by omega) hx, map_zero, proj_other h (bt_mem hx), map_zero]
  refine T_ind ((pr f g).comp (dd R V))
    (pr ((chains R K).δ p f) g + (-1 : R)^p • pr f ((chains R K).δ q g))
    (fun k m _ x hx y hy => ?_) ht
  change pr f g (dd R V (x ⊗ₜ y)) = pr ((chains R K).δ p f) g (x ⊗ₜ y) +
    (-1 : R)^p * pr f ((chains R K).δ q g) (x ⊗ₜ y)
  rw [dd_tmul, map_add, pr_tmul, pr_tmul, pr_tmul, pr_tmul, key f hx, key g hy]
  congr 1
  by_cases h : k = p
  · subst h
    rw [J_chain hx, map_smul, map_smul, smul_eq_mul, mul_assoc]
  · rw [J_chain hx, map_smul, proj_other (by omega) hx]; simp

variable (o : Directions K)

/-- The cup product of two cochains, `f ∪ g = (f ⊗ g) ∘ Δ`, in the degree `n = p + q`. -/
def cup {p q n : ℕ} (_ : p + q = n) (f : (chains R K).Co p) (g : (chains R K).Co q) :
    (chains R K).Co n := (pr f g).comp (o.Δ R n)

/-- The definition of the statement: the value on the front times the value on the back. -/
theorem cup_apply {p q n : ℕ} (e : p + q = n) (f : (chains R K).Co p) (g : (chains R K).Co q)
    (l : List V) (hl : l.length = n+1) (hK : l.toFinset ∈ K.faces) (h : l.Pairwise o.lt) :
    cup o e f g (sx R l hl hK) =
      f (sx R (l.take (p+1)) (by rw [List.length_take]; omega)
        (sub_face (List.take_sublist _ _) hK)) *
      g (sx R (l.drop p) (by rw [List.length_drop]; omega)
        (sub_face (List.drop_sublist _ _) hK)) := by
  change pr f g (o.Δ R n _) = _
  rw [o.Δ_sx l hl hK h, split_sum, map_sum, Finset.sum_eq_single p]
  · rw [pr_tmul]
    congr 2
    · exact proj_val (sx R (l.take (p+1)) _ _)
    · exact proj_val (sx R (l.drop p) _ _)
  · intro k hk hn
    have hk := Finset.mem_range.mp hk
    rw [pr_tmul, proj_word (l.take (k+1)) (by rw [List.length_take]; omega), map_zero, zero_mul]
  · intro hp
    exact (hp (Finset.mem_range.mpr (by omega))).elim

/-- Step 1. The coboundary of a product. -/
theorem leibniz {p q n : ℕ} (e : p + q = n) (f : (chains R K).Co p) (g : (chains R K).Co q) :
    (chains R K).δ n (cup o e f g) =
      cup o (show (p+1) + q = n+1 by omega) ((chains R K).δ p f) g +
      (-1 : R)^p • cup o (show p + (q+1) = n+1 by omega) f ((chains R K).δ q g) := by
  ext x
  change pr f g (o.Δ R n ((chains R K).bd n x)) = _
  have c : dd R V (o.Δ R (n+1) x) = o.Δ R n ((chains R K).bd n x) :=
    congrArg Subtype.val ((o.Δhom R).comm n x)
  exact (congrArg (pr f g) c.symm).trans (pr_dd f g ((o.Δhom R).f (n+1) x).property)

/-- The associative law for cochains. -/
theorem assoc {p q r m k n : ℕ} (e₁ : p + q = m) (e₂ : m + r = n) (e₃ : q + r = k)
    (e₄ : p + k = n) (f : (chains R K).Co p) (g : (chains R K).Co q) (h : (chains R K).Co r) :
    cup o e₂ (cup o e₁ f g) h = cup o e₄ f (cup o e₃ g h) := by
  refine o.ext fun l hl hK hs => ?_
  rw [cup_apply o e₂ _ _ l hl hK hs, cup_apply o e₄ _ _ l hl hK hs,
    cup_apply o e₁ _ _ _ _ _ (hs.sublist (List.take_sublist _ _)),
    cup_apply o e₃ _ _ _ _ _ (hs.sublist (List.drop_sublist _ _)), mul_assoc]
  have a1 : (l.take (m+1)).take (p+1) = l.take (p+1) := by
    rw [List.take_take]; congr 1; omega
  have a2 : (l.take (m+1)).drop p = (l.drop p).take (q+1) := by
    rw [List.drop_take]; congr 1; omega
  have a3 : l.drop m = (l.drop p).drop q := by rw [List.drop_drop, e₁]
  simp only [a1, a2, a3]

/-- The constant function 1 on the vertices. -/
def unit (R : Type) [CommRing R] (K : Complex V) : (chains R K).Co 0 :=
  (ep R).comp (C R K 1).subtype
lemma unit_vertex (v : V) (hl : [v].length = 0+1) (hK : [v].toFinset ∈ K.faces) :
    unit R K (sx R [v] hl hK) = 1 := by
  change ep R (word R [v]) = 1
  rw [word_one, ep_vtx]
lemma unit_cocycle : unit R K ∈ (chains R K).ZC 0 := Cx.mem_ZC.mpr ep_bd
lemma unit_sx (l : List V) (hl : l.length = 0+1) (hK : l.toFinset ∈ K.faces) :
    unit R K (sx R l hl hK) = 1 := by
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
  exact unit_vertex v hl hK

theorem unit_cup {n : ℕ} (e : 0 + n = n) (f : (chains R K).Co n) :
    cup o e (unit R K) f = f := by
  refine o.ext fun l hl hK hs => ?_
  rw [cup_apply o e _ _ l hl hK hs, unit_sx, one_mul]; rfl
theorem cup_unit {n : ℕ} (e : n + 0 = n) (f : (chains R K).Co n) :
    cup o e f (unit R K) = f := by
  refine o.ext fun l hl hK hs => ?_
  rw [cup_apply o e _ _ l hl hK hs, unit_sx, mul_one]
  simp only [show l.take (n+1) = l from List.take_of_length_le hl.le]

/-- Products of cocycles are cocycles. -/
lemma cup_cocycle {p q n : ℕ} (e : p + q = n) {f : (chains R K).Co p} {g : (chains R K).Co q}
    (hf : f ∈ (chains R K).ZC p) (hg : g ∈ (chains R K).ZC q) :
    cup o e f g ∈ (chains R K).ZC n := by
  change (chains R K).δ n _ = 0
  rw [leibniz, show (chains R K).δ p f = 0 from hf, show (chains R K).δ q g = 0 from hg]
  simp [cup, pr_zero_left, pr_zero_right]

/-- The product of a coboundary and a cocycle is a coboundary. -/
lemma cup_bound_left {p q n : ℕ} (e : p + q = n) {f : (chains R K).Co p} {g : (chains R K).Co q}
    (hf : f ∈ (chains R K).BC p) (hg : g ∈ (chains R K).ZC q) :
    cup o e f g ∈ (chains R K).BC n := by
  match p, f, hf with
  | 0, f, hf =>
    rw [show f = 0 from hf, cup, pr_zero_left, LinearMap.zero_comp]; exact Submodule.zero_mem _
  | p+1, f, ⟨u, hu⟩ =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨p+q, by omega⟩
    refine ⟨cup o (show p + q = m by omega) u g, ?_⟩
    rw [leibniz, show (chains R K).δ q g = 0 from hg, hu]
    simp [cup, pr_zero_right]

/-- The product of a cocycle and a coboundary is a coboundary. -/
lemma cup_bound_right {p q n : ℕ} (e : p + q = n) {f : (chains R K).Co p} {g : (chains R K).Co q}
    (hf : f ∈ (chains R K).ZC p) (hg : g ∈ (chains R K).BC q) :
    cup o e f g ∈ (chains R K).BC n := by
  match q, g, hg with
  | 0, g, hg =>
    rw [show g = 0 from hg, cup, pr_zero_right, LinearMap.zero_comp]; exact Submodule.zero_mem _
  | q+1, g, ⟨u, hu⟩ =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨p+q, by omega⟩
    refine ⟨(-1 : R)^p • cup o (show p + q = m by omega) f u, ?_⟩
    rw [map_smul, leibniz, show (chains R K).δ p f = 0 from hf, hu, smul_add, smul_smul, ← mul_pow]
    simp [cup, pr_zero_left]

lemma cup_add_left {p q n : ℕ} (e : p + q = n) (f f' : (chains R K).Co p)
    (g : (chains R K).Co q) : cup o e (f + f') g = cup o e f g + cup o e f' g := by
  refine o.ext fun l hl hK hs => ?_
  simp only [LinearMap.add_apply, cup_apply o e _ _ l hl hK hs, add_mul]
lemma cup_add_right {p q n : ℕ} (e : p + q = n) (f : (chains R K).Co p)
    (g g' : (chains R K).Co q) : cup o e f (g + g') = cup o e f g + cup o e f g' := by
  refine o.ext fun l hl hK hs => ?_
  simp only [LinearMap.add_apply, cup_apply o e _ _ l hl hK hs, mul_add]
lemma cup_smul_left {p q n : ℕ} (e : p + q = n) (r : R) (f : (chains R K).Co p)
    (g : (chains R K).Co q) : cup o e (r • f) g = r • cup o e f g := by
  refine o.ext fun l hl hK hs => ?_
  simp only [LinearMap.smul_apply, cup_apply o e _ _ l hl hK hs, smul_eq_mul, mul_assoc]
lemma cup_smul_right {p q n : ℕ} (e : p + q = n) (r : R) (f : (chains R K).Co p)
    (g : (chains R K).Co q) : cup o e f (r • g) = r • cup o e f g := by
  refine o.ext fun l hl hK hs => ?_
  simp only [LinearMap.smul_apply, cup_apply o e _ _ l hl hK hs, smul_eq_mul, mul_left_comm]

/-- The product `H^p(K) × H^q(K) → H^n(K)` of classes for `n = p + q`. -/
def prod {p q n : ℕ} (e : p + q = n) :
    (chains R K).HC p →ₗ[R] (chains R K).HC q →ₗ[R] (chains R K).HC n :=
  Submodule.liftQ _
    { toFun := fun f => Submodule.mapQ _ _
        { toFun := fun g => ⟨cup o e f.val g.val, cup_cocycle o e f.property g.property⟩
          map_add' := fun g g' => Subtype.ext (cup_add_right o e _ _ _)
          map_smul' := fun r g => Subtype.ext (cup_smul_right o e r _ _) }
        fun _ hg => cup_bound_right o e f.property hg
      map_add' := fun f f' => by
        ext g
        exact congrArg Cx.ccl (Subtype.ext (cup_add_left o e f.val f'.val g.val))
      map_smul' := fun r f => by
        ext g
        exact congrArg Cx.ccl (Subtype.ext (cup_smul_left o e r f.val g.val)) }
    fun f hf => by
      apply LinearMap.mem_ker.mpr
      ext g
      exact (Cx.ccl_zero _).mpr (cup_bound_left o e hf g.property)

lemma prod_ccl {p q n : ℕ} (e : p + q = n) (f : (chains R K).ZC p) (g : (chains R K).ZC q) :
    prod o e (Cx.ccl f) (Cx.ccl g) =
      Cx.ccl ⟨cup o e f.val g.val, cup_cocycle o e f.property g.property⟩ := rfl

theorem prod_assoc {p q r m k n : ℕ} (e₁ : p + q = m) (e₂ : m + r = n) (e₃ : q + r = k)
    (e₄ : p + k = n) (x : (chains R K).HC p) (y : (chains R K).HC q) (z : (chains R K).HC r) :
    prod o e₂ (prod o e₁ x y) z = prod o e₄ x (prod o e₃ y z) := by
  obtain ⟨f, rfl⟩ := Cx.ccl_onto x
  obtain ⟨g, rfl⟩ := Cx.ccl_onto y
  obtain ⟨h, rfl⟩ := Cx.ccl_onto z
  exact congrArg Cx.ccl (Subtype.ext (assoc o e₁ e₂ e₃ e₄ f.val g.val h.val))

/-- The class of the constant function 1. -/
def one (R : Type) [CommRing R] (K : Complex V) : (chains R K).HC 0 :=
  Cx.ccl ⟨unit R K, unit_cocycle⟩
theorem one_prod {n : ℕ} (e : 0 + n = n) (x : (chains R K).HC n) : prod o e (one R K) x = x := by
  obtain ⟨f, rfl⟩ := Cx.ccl_onto x
  exact congrArg Cx.ccl (Subtype.ext (unit_cup o e f.val))
theorem prod_one {n : ℕ} (e : n + 0 = n) (x : (chains R K).HC n) : prod o e x (one R K) = x := by
  obtain ⟨f, rfl⟩ := Cx.ccl_onto x
  exact congrArg Cx.ccl (Subtype.ext (cup_unit o e f.val))

/-- The cochain with given values on the simplices in the order of the directions. -/
def values (n : ℕ) (F : List V → R) : (chains R K).Co n :=
  (o.basis R n).choose.constr R fun s => F (o.ord ⟨s.val, s.property.1⟩)

lemma values_sx {n : ℕ} (F : List V → R) (l : List V) (hl : l.length = n+1)
    (hK : l.toFinset ∈ K.faces) (h : l.Pairwise o.lt) : values o n F (sx R l hl hK) = F l := by
  have hb := (o.basis R n).choose_spec
  let s : {s : Finset V // s ∈ K.faces ∧ s.card = n+1} :=
    ⟨l.toFinset, hK, (List.toFinset_card_of_nodup (o.nodup hK h)).trans hl⟩
  have e : sx R l hl hK = (o.basis R n).choose s := by
    rw [hb]; exact Subtype.ext (congrArg (word R) (o.ord_eq hK h).symm)
  rw [e, values, Module.Basis.constr_basis, o.ord_eq hK h]

lemma sum_val {ι : Type} [Fintype ι] {n : ℕ} (F : ι → (chains R K).X n) :
    (∑ i, F i).val = ∑ i, (F i).val :=
  map_sum (C R K (n+1)).subtype F Finset.univ

/-- The boundary of an edge. -/
lemma bd_edge (a b : V) (hK : [a, b].toFinset ∈ K.faces) :
    (chains R K).bd 0 (sx R [a, b] rfl hK) =
      sx R [b] rfl (sub_face (by simp) hK) - sx R [a] rfl (sub_face (by simp) hK) := by
  apply Subtype.ext
  rw [bd_val]
  change d R (word R [a, b]) = word R [b] - word R [a]
  simp [word, d_join]

/-- The boundary of a triangle. -/
lemma bd_triangle (a b c : V) (hK : [a, b, c].toFinset ∈ K.faces) :
    (chains R K).bd 1 (sx R [a, b, c] rfl hK) =
      sx R [b, c] rfl (sub_face (by simp) hK) - sx R [a, c] rfl (sub_face (by simp) hK) +
        sx R [a, b] rfl (sub_face (by simp) hK) := by
  apply Subtype.ext
  rw [bd_val]
  change d R (word R [a, b, c]) = word R [b, c] - word R [a, c] + word R [a, b]
  simp [word, d_join, mul_sub, sub_add]

/-- The product of two cochains of degree 1 on an ordered triangle. -/
lemma cup_triangle (f g : (chains R K).Co 1) (a b c : V) (hK : [a, b, c].toFinset ∈ K.faces)
    (h : [a, b, c].Pairwise o.lt) :
    cup o (show 1 + 1 = 2 from rfl) f g (sx R [a, b, c] rfl hK) =
      f (sx R [a, b] rfl (sub_face (by simp) hK)) * g (sx R [b, c] rfl (sub_face (by simp) hK)) :=
  cup_apply o rfl f g [a, b, c] rfl hK h

end Arche.Lessons.SimplicialCohomology.CupFormula
