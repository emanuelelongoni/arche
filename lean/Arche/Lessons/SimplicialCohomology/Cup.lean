import Arche.Lessons.SimplicialCohomology.Carriers
import Arche.Lessons.SimplicialCohomology.CupFormula

/-! The pairs of faces of one simplex are acyclic. So the product of classes does not depend on the
directions, the factors can be exchanged up to a sign, and simplicial maps preserve products. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.Cup
open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared Pairs CupFormula Carriers
open scoped TensorProduct

variable {R : Type} [CommRing R] {V W : Type} [Finite V] [DecidableEq V] [Finite W]
  [DecidableEq W]

section pieces
variable (R V) in
/-- The augmentation `ε([u] ⊗ [v]) = 1` of the pairs. -/
def eps : E R V ⊗[R] E R V →ₗ[R] R := (LinearMap.mul' R R).comp (TensorProduct.map (ep R) (ep R))
omit [Finite V] [DecidableEq V] in
@[simp] lemma eps_tmul (x y : E R V) : eps R V (x ⊗ₜ y) = ep R x * ep R y := rfl

variable (R) in
/-- The map `η(c) = ε(c)[a]`. -/
def eta (a : V) : E R V →ₗ[R] E R V := (ep R).smulRight (vtx R a)
omit [Finite V] [DecidableEq V] in
@[simp] lemma eta_apply (a : V) (x : E R V) : eta R a x = ep R x • vtx R a := rfl

variable (R) in
/-- The homotopy `H = s ⊗ 1 + η ⊗ s` of Step 3, where `s` puts `a` in front. -/
def fillPair (a : V) : E R V ⊗[R] E R V →ₗ[R] E R V ⊗[R] E R V :=
  TensorProduct.map (front R a) LinearMap.id + TensorProduct.map (eta R a) (front R a)
omit [Finite V] [DecidableEq V] in
@[simp] lemma fillPair_tmul (a : V) (x y : E R V) : fillPair R a (x ⊗ₜ y) =
    (vtx R a * x) ⊗ₜ y + (ep R x • vtx R a) ⊗ₜ (vtx R a * y) := rfl

variable {K : Complex V} {n : ℕ} {t : E R V ⊗[R] E R V}

lemma ep_J {k : ℕ} {x : E R V} (hx : x ∈ C R K (k+1)) : ep R (J R V x) = ep R x := by
  rw [J_chain hx, map_smul]
  cases k with
  | zero => simp
  | succ k => rw [ep_chain hx, smul_zero]
lemma ep_bt {k : ℕ} {x : E R V} (hx : x ∈ C R K (k+1)) : ep R (bt R V x) = 0 := by
  rw [bt_apply, map_sub, map_smul, ep_one, smul_zero, sub_zero, ep, LinearMap.comp_apply,
    dd_zero hx, map_zero]

/-- Step 3. `∂H + H∂ = 1 - η ⊗ η`. -/
lemma pair_homotopy (a : V) (ht : t ∈ T R K n) :
    dd R V (fillPair R a t) + fillPair R a (dd R V t) =
      t - eps R V t • (vtx R a ⊗ₜ vtx R a) := by
  refine T_ind ((dd R V).comp (fillPair R a) + (fillPair R a).comp (dd R V))
    (LinearMap.id - (eps R V).smulRight (vtx R a ⊗ₜ[R] vtx R a)) (fun p q _ x hx y hy => ?_) ht
  change dd R V (fillPair R a (x ⊗ₜ y)) + fillPair R a (dd R V (x ⊗ₜ y)) =
    x ⊗ₜ y - eps R V (x ⊗ₜ y) • (vtx R a ⊗ₜ vtx R a)
  rw [fillPair_tmul, map_add, dd_tmul, dd_tmul, dd_tmul, map_add, fillPair_tmul, fillPair_tmul,
    ep_J hx, ep_bt hx, bt_join, bt_join, J_join, unitPart_chain hx, unitPart_chain hy, map_smul,
    map_smul, bt_vtx, J_vtx, eps_tmul, mul_comm (ep R x)]
  simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.neg_tmul, zero_smul,
    smul_zero, TensorProduct.zero_tmul, sub_zero, zero_add, add_zero, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', mul_smul]
  abel

lemma eps_high (ht : t ∈ T R K (n+1)) : eps R V t = 0 := by
  refine T_ind (eps R V) 0 (fun p q e x hx y hy => ?_) ht
  rw [eps_tmul]
  cases p with
  | zero =>
    obtain rfl : q = n+1 := by omega
    rw [ep_chain hy, mul_zero]; rfl
  | succ p => rw [ep_chain hx, zero_mul]; rfl

lemma dd_low (ht : t ∈ T R K 0) : dd R V t = 0 := by
  refine T_ind (dd R V) 0 (fun p q e x hx y hy => ?_) ht
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
  rw [dd_tmul, bt_zero hx, bt_zero hy]; simp

/-- For a vertex `a` of `σ` the homotopy stays inside the pairs of faces of `σ`. -/
lemma fillPair_mem {σ : Finset V} {a : V} (ha : a ∈ σ) (ht : t ∈ T R (simplex σ) n) :
    fillPair R a t ∈ T R (simplex σ) (n+1) := by
  have ap : ∀ s ∈ (simplex σ).faces, insert a s ∈ (simplex σ).faces :=
    fun s hs => Finset.insert_subset ha hs
  have m : vtx R a ∈ C R (simplex σ) 1 := by
    rw [← word_one]; exact gen R (l := [a]) (by simpa [simplex] using ha)
  refine T_map _ _ (fun p q e x hx y hy => ?_) ht
  rw [fillPair_tmul]
  refine Submodule.add_mem _ (T_gen (by omega) (join_mem R a (fun s hs _ => ap s hs) hx) hy) ?_
  cases p with
  | zero =>
    exact T_gen (p := 0) (q := n+1) (by omega) (Submodule.smul_mem _ _ m) (by
      obtain rfl : q = n := by omega
      exact join_mem R a (fun s hs _ => ap s hs) hy)
  | succ p =>
    rw [ep_chain hx, zero_smul, TensorProduct.zero_tmul]; exact Submodule.zero_mem _

/-- Step 3. The pairs of faces of the simplices `A σ` are acyclic pieces of the pairs of `K`. -/
def pairPieces (R : Type) [CommRing R] (L : Complex W) (K : Complex V) (A : Finset W → Finset V)
    (le : ∀ σ ∈ L.faces, A σ ∈ K.faces) (mono : ∀ σ τ, σ ⊆ τ → A σ ⊆ A τ)
    (ne : ∀ σ, σ.Nonempty → (A σ).Nonempty) : Pieces L (D R K) := by
  have up : ∀ σ ∈ L.faces, ∀ n, T R (simplex (A σ)) n ≤ T R K n :=
    fun σ h n => T_mono (fun s hs => K.down (le σ h) hs) n
  exact
  { ε := (eps R V).comp (T R K 0).subtype
    aug := fun x => by
      refine T_ind ((eps R V).comp (dd R V)) 0 (fun p q _ x hx y hy => ?_) x.property
      change eps R V (dd R V (x ⊗ₜ y)) = 0
      rw [dd_tmul, map_add, eps_tmul, eps_tmul, ep_bt hx, ep_bt hy]; simp
    P := fun σ n => (T R (simplex (A σ)) n).comap (T R K n).subtype
    sub := fun σ _ _ n x hx => dd_mem hx
    mono := fun σ _ τ _ _ h n x hx => T_mono (fun s hs => Finset.Subset.trans hs (mono σ τ h)) n hx
    onto := fun σ h hn r => by
      obtain ⟨a, ha⟩ := ne σ hn
      have m : vtx R a ∈ C R (simplex (A σ)) 1 := by
        rw [← word_one]; exact gen R (l := [a]) (by simpa [simplex] using ha)
      have g : r • (vtx R a ⊗ₜ vtx R a) ∈ T R (simplex (A σ)) 0 :=
        Submodule.smul_mem _ r (T_gen (p := 0) (q := 0) rfl m m)
      refine ⟨⟨_, up σ h 0 g⟩, g, ?_⟩
      change eps R V (r • (vtx R a ⊗ₜ vtx R a)) = r
      simp
    low := fun σ h hn x hx e => by
      obtain ⟨a, ha⟩ := ne σ hn
      have g := fillPair_mem ha hx
      refine ⟨⟨_, up σ h 1 g⟩, g, Subtype.ext ?_⟩
      have k := pair_homotopy a x.property
      rwa [dd_low x.property, map_zero, add_zero, show eps R V x.val = 0 from e, zero_smul,
        sub_zero] at k
    high := fun σ h hn n x hx e => by
      obtain ⟨a, ha⟩ := ne σ hn
      have g := fillPair_mem ha hx
      refine ⟨⟨_, up σ h _ g⟩, g, Subtype.ext ?_⟩
      have k := pair_homotopy a x.property
      rwa [show dd R V x.val = 0 from congrArg Subtype.val e, map_zero, add_zero,
        eps_high x.property, zero_smul, sub_zero] at k }
end pieces

section comparison
variable {K : Complex V}

/-- `Δ` sends a simplex on `σ` to pairs of faces of `σ`. -/
lemma Δ_carried (o : Directions K) (n : ℕ) (l : List V) (hl : l.length = n+1)
    (hK : l.toFinset ∈ K.faces) (hn : l.Nodup) :
    o.Δ R n (sx R l hl hK) ∈ T R (simplex l.toFinset) n := by
  obtain ⟨t, p, q⟩ := o.sort l hK hn
  have e : t.toFinset = l.toFinset := List.toFinset_eq_of_perm _ _ p
  have m : o.Δ R n (sx R t (p.length_eq.trans hl) (e ▸ hK)) ∈ T R (simplex l.toFinset) n := by
    rw [o.Δ_sx t _ _ q]
    exact split_mem t (p.length_eq.trans hl) e.le
  rcases sx_perm (R := R) p.symm hl hK (p.length_eq.trans hl) (e ▸ hK) with w | w
  · rwa [w]
  · rw [w, map_neg]; exact Submodule.neg_mem _ m

lemma Δ_unital (o : Directions K) (v : V) (hv : [v].toFinset ∈ K.faces) :
    o.Δ R 0 (sx R [v] rfl hv) = vtx R v ⊗ₜ vtx R v := by
  rw [o.Δ_sx _ _ _ (by simp)]; simp [split, word]

/-- The linear function `f ⊗ g` on the pairs, for cocycles `f` and `g`. -/
def tens {p q : ℕ} (n : ℕ) (f : (chains R K).ZC p) (g : (chains R K).ZC q) : (D R K).ZC n :=
  ⟨(pr f.val g.val).comp (T R K n).subtype, Cx.mem_ZC.mpr fun x => by
    refine (pr_dd f.val g.val x.property).trans ?_
    rw [show (chains R K).δ p f.val = 0 from f.property,
      show (chains R K).δ q g.val = 0 from g.property, pr_zero_left, pr_zero_right]
    simp⟩

/-- The product of classes is the image of `f ⊗ g` under `Δ`. -/
lemma prod_tens (o : Directions K) {p q n : ℕ} (e : p + q = n) (f : (chains R K).ZC p)
    (g : (chains R K).ZC q) :
    prod o e (Cx.ccl f) (Cx.ccl g) = (o.Δhom R).onHC n (Cx.ccl (tens n f g)) := rfl

/-- The pieces for the pairs of faces of the simplices of `K` itself. -/
def own (R : Type) [CommRing R] (K : Complex V) : Pieces K (D R K) :=
  pairPieces R K K id (fun _ h => h) (fun _ _ h => h) (fun _ h => h)

lemma own_carried (o : Directions K) (n : ℕ) : Carried (own R K) ((o.Δhom R).f n) :=
  fun l hl hK hn => Δ_carried o n l hl hK hn
lemma own_unital (o : Directions K) : Unital (own R K) (o.Δhom R) := fun v hv => by
  change eps R V (o.Δ R 0 _) = 1
  rw [Δ_unital]; simp

/-- Step 4, part (b). The product does not depend on the directions. -/
theorem independent (o o' : Directions K) {p q n : ℕ} (e : p + q = n) :
    prod (R := R) o e = prod o' e := by
  ext x y
  change prod o e (Cx.ccl x) (Cx.ccl y) = prod o' e (Cx.ccl x) (Cx.ccl y)
  rw [prod_tens, prod_tens, (carriers (own R K) (o.Δhom R) (o'.Δhom R) (own_carried o)
    (own_carried o') (own_unital o) (own_unital o')).2.2 n]

variable (R K) in
/-- `τ(a ⊗ b) = (-1)^{deg a deg b} b ⊗ a` on the pairs of degree `n`. -/
def swap (n : ℕ) : E R V ⊗[R] E R V →ₗ[R] E R V ⊗[R] E R V :=
  ∑ p ∈ Finset.range (n+1), (-1 : R)^(p*(n-p)) •
    (TensorProduct.comm R (E R V) (E R V)).toLinearMap.comp
      (TensorProduct.map ((C R K (p+1)).subtype.comp (proj R K p))
        ((C R K (n-p+1)).subtype.comp (proj R K (n-p))))

lemma swap_tmul {p q n : ℕ} (e : p + q = n) {x y : E R V} (hx : x ∈ C R K (p+1))
    (hy : y ∈ C R K (q+1)) : swap R K n (x ⊗ₜ y) = (-1 : R)^(p*q) • (y ⊗ₜ x) := by
  obtain rfl : q = n - p := by omega
  rw [swap, LinearMap.sum_apply, Finset.sum_eq_single p]
  · change (-1 : R)^(p*(n-p)) • ((proj R K (n-p) y).val ⊗ₜ[R] (proj R K p x).val) = _
    rw [proj_mem hx, proj_mem hy]
  · intro k _ hk
    change (-1 : R)^(k*(n-k)) • ((proj R K (n-k) y).val ⊗ₜ[R] (proj R K k x).val) = 0
    rw [show proj R K k x = 0 from proj_other (by omega) hx]
    change _ • (_ ⊗ₜ[R] (0 : E R V)) = _
    rw [TensorProduct.tmul_zero, smul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

lemma swap_mem {L : Complex V} (h : L.faces ⊆ K.faces) {n : ℕ} {t : E R V ⊗[R] E R V}
    (ht : t ∈ T R L n) : swap R K n t ∈ T R L n := by
  refine T_map _ _ (fun p q e x hx y hy => ?_) ht
  rw [swap_tmul e (C_mono h _ hx) (C_mono h _ hy)]
  exact Submodule.smul_mem _ _ (T_gen (by omega) hy hx)

/-- `τ` commutes with `∂`. -/
lemma swap_dd {n : ℕ} {t : E R V ⊗[R] E R V} (ht : t ∈ T R K (n+1)) :
    dd R V (swap R K (n+1) t) = swap R K n (dd R V t) := by
  refine T_ind ((dd R V).comp (swap R K (n+1))) ((swap R K n).comp (dd R V))
    (fun p q e x hx y hy => ?_) ht
  change dd R V (swap R K (n+1) (x ⊗ₜ y)) = swap R K n (dd R V (x ⊗ₜ y))
  have one : swap R K n (bt R V x ⊗ₜ y) = ((-1 : R)^(p*q) * (-1 : R)^q) • (y ⊗ₜ bt R V x) := by
    cases p with
    | zero => rw [bt_zero hx]; simp
    | succ p =>
      rw [swap_tmul (by omega) (bt_mem hx) hy, ← pow_add,
        show (p+1)*q+q = p*q+2*q by ring, pow_add, pow_mul]
      simp
  have two : swap R K n (x ⊗ₜ bt R V y) = ((-1 : R)^(p*q) * (-1 : R)^p) • (bt R V y ⊗ₜ x) := by
    cases q with
    | zero => rw [bt_zero hy]; simp
    | succ q =>
      rw [swap_tmul (by omega) hx (bt_mem hy), ← pow_add,
        show p*(q+1)+p = p*q+2*p by ring, pow_add, pow_mul]
      simp
  rw [swap_tmul e hx hy, map_smul, dd_tmul, dd_tmul, J_chain hx, J_chain hy, map_add,
    ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, one, two, smul_add,
    smul_smul, smul_smul, mul_left_comm, ← mul_pow]
  simp [add_comm]

/-- `τ` as a chain map. -/
def swapHom (R : Type) [CommRing R] (K : Complex V) : Cx.Hom (D R K) (D R K) where
  f n := (swap R K n).restrict fun _ h => swap_mem (fun _ h => h) h
  comm _ x := Subtype.ext (swap_dd x.property)

/-- Step 4, part (b). The rule for exchanging the factors. -/
theorem exchange (o : Directions K) {p q n : ℕ} (e : p + q = n) (e' : q + p = n)
    (x : (chains R K).HC p) (y : (chains R K).HC q) :
    prod o e' y x = (-1 : R)^(p*q) • prod o e x y := by
  obtain ⟨f, rfl⟩ := Cx.ccl_onto x
  obtain ⟨g, rfl⟩ := Cx.ccl_onto y
  have car : ∀ n, Carried (own R K) (((swapHom R K).comp (o.Δhom R)).f n) :=
    fun n l hl hK hn => swap_mem (fun _ hs => K.down hK hs) (Δ_carried o n l hl hK hn)
  have uni : Unital (own R K) ((swapHom R K).comp (o.Δhom R)) := fun v hv => by
    have m : vtx R v ∈ C R K 1 := by rw [← word_one]; exact gen R hv
    change eps R V (swap R K 0 (o.Δ R 0 _)) = 1
    rw [Δ_unital, swap_tmul (p := 0) (q := 0) rfl m m]; simp
  have same := (carriers (own R K) (o.Δhom R) _ (own_carried o) car (own_unital o) uni).2.2 n
  have sw : (swapHom R K).onHC n (Cx.ccl (tens n g f)) =
      (-1 : R)^(p*q) • Cx.ccl (tens n f g) := by
    refine congrArg Cx.ccl (Subtype.ext (LinearMap.ext fun t => ?_))
    refine T_ind ((pr g.val f.val).comp (swap R K n)) ((-1 : R)^(p*q) • pr f.val g.val)
      (fun k m h a ha b hb => ?_) t.property
    change pr g.val f.val (swap R K n (a ⊗ₜ b)) = (-1 : R)^(p*q) * pr f.val g.val (a ⊗ₜ b)
    rw [swap_tmul h ha hb, map_smul, pr_tmul, pr_tmul, smul_eq_mul, mul_comm (g.val _)]
    by_cases hk : k = p
    · obtain rfl := hk
      obtain rfl : m = q := by omega
      rfl
    · rw [proj_other (by omega) ha]; simp
  have res := LinearMap.congr_fun same (Cx.ccl (tens n g f))
  rw [Cx.Hom.onHC_comp, sw, map_smul] at res
  exact res

variable {L : Complex W} {φ : W → V}

/-- `φ_* ⊗ φ_*` as a chain map. -/
def pushPair (R : Type) [CommRing R] (h : IsMap L K φ) : Cx.Hom (D R L) (D R K) where
  f n := (TensorProduct.map (push R φ).toLinearMap (push R φ).toLinearMap).restrict fun t ht =>
    T_map _ _ (fun _ _ e _ hx _ hy =>
      T_gen e (Boundary.preserves R h hx) (Boundary.preserves R h hy)) ht
  comm n x := by
    have b : ∀ {k : ℕ} {x : E R W}, x ∈ C R L (k+1) →
        bt R V (push R φ x) = push R φ (bt R W x) := by
      intro k x hx
      cases k with
      | zero => rw [bt_zero hx, bt_zero (Boundary.preserves R h hx), map_zero]
      | succ k =>
        rw [bt_chain hx, bt_chain (Boundary.preserves R h hx)]
        simpa [diff] using Boundary.commute R φ true hx
    apply Subtype.ext
    let P := TensorProduct.map (push R φ).toLinearMap (push R φ).toLinearMap
    refine T_ind ((dd R V).comp P) (P.comp (dd R W)) (fun p q _ x hx y hy => ?_) x.property
    change dd R V (push R φ x ⊗ₜ push R φ y) = P (dd R W (x ⊗ₜ y))
    rw [dd_tmul, dd_tmul, map_add, b hx, b hy, J_chain hx, J_chain (Boundary.preserves R h hx)]
    change _ = push R φ (bt R W x) ⊗ₜ push R φ y +
      push R φ ((-1 : R)^p • x) ⊗ₜ push R φ (bt R W y)
    rw [map_smul]

/-- Step 4, part (c). Simplicial maps preserve products. -/
theorem natural (h : IsMap L K φ) (o : Directions K) (o' : Directions L) {p q n : ℕ}
    (e : p + q = n) (x : (chains R K).HC p) (y : (chains R K).HC q) :
    (pushHom h).onHC n (prod o e x y) =
      prod o' e ((pushHom h).onHC p x) ((pushHom h).onHC q y) := by
  obtain ⟨f, rfl⟩ := Cx.ccl_onto x
  obtain ⟨g, rfl⟩ := Cx.ccl_onto y
  let Q : Pieces L (D R K) := pairPieces R L K (fun σ => σ.image φ) h
    (fun _ _ g => Finset.image_subset_image g) (fun _ g => g.image φ)
  have c1 : ∀ n, Carried Q (((o.Δhom R).comp (pushHom h)).f n) := by
    intro n l hl hK hn
    change o.Δ R n ((pushHom h).f n (sx R l hl hK)) ∈ T R (simplex (l.toFinset.image φ)) n
    refine mem_of_simplex (h _ hK) _ _ (fun u hu hu' un us => ?_) _
      (Boundary.preserves R (K := simplex l.toFinset) (fun s hs => Finset.image_subset_image hs) ?_)
    · exact T_mono (fun s hs => Finset.Subset.trans hs us) _ (Δ_carried o n u hu hu' un)
    · change word R l ∈ C R (simplex l.toFinset) (n+1)
      rw [← hl]; exact gen R (Finset.Subset.refl _)
  have c2 : ∀ n, Carried Q (((pushPair R h).comp (o'.Δhom R)).f n) := by
    intro n l hl hK hn
    refine T_map (T R (simplex (l.toFinset.image φ)) n)
      (TensorProduct.map (push R φ).toLinearMap (push R φ).toLinearMap)
      (fun p q e x hx y hy => ?_) (Δ_carried o' n l hl hK hn)
    have m : IsMap (simplex l.toFinset) (simplex (l.toFinset.image φ)) φ :=
      fun s hs => Finset.image_subset_image hs
    exact T_gen e (Boundary.preserves R m hx) (Boundary.preserves R m hy)
  have push_one : ∀ v, push R φ (vtx R v) = vtx R (φ v) := fun v => by
    rw [← word_one, Boundary.onWord, List.map_singleton, word_one]
  have u1 : Unital Q ((o.Δhom R).comp (pushHom h)) := fun v hv => by
    have hv' : [φ v].toFinset ∈ K.faces := by simpa using h _ hv
    have e : (pushHom h).f 0 (sx R [v] rfl hv) = sx R [φ v] rfl hv' :=
      Subtype.ext (Boundary.onWord R φ [v])
    change eps R V (o.Δ R 0 ((pushHom h).f 0 _)) = 1
    rw [e, Δ_unital]; simp
  have u2 : Unital Q ((pushPair R h).comp (o'.Δhom R)) := fun v hv => by
    change eps R V (TensorProduct.map (push R φ).toLinearMap (push R φ).toLinearMap
      (o'.Δ R 0 _)) = 1
    rw [Δ_unital]
    change eps R V (push R φ (vtx R v) ⊗ₜ push R φ (vtx R v)) = 1
    rw [push_one]; simp
  have same := (carriers Q _ _ c1 c2 u1 u2).2.2 n
  have pull : (pushPair R h).onHC n (Cx.ccl (tens n f g)) =
      Cx.ccl (tens n ⟨_, (pushHom h).pull_cocycle f.property⟩
        ⟨_, (pushHom h).pull_cocycle g.property⟩) := by
    have pro : ∀ {p k : ℕ} (f : (chains R K).Co p) {x : E R W}, x ∈ C R L (k+1) →
        f (proj R K p (push R φ x)) = f ((pushHom h).f p (proj R L p x)) := by
      intro p k f x hx
      by_cases hk : k = p
      · subst hk
        rw [proj_mem hx, proj_mem (Boundary.preserves R h hx)]; rfl
      · rw [proj_other (by omega) hx, proj_other (by omega) (Boundary.preserves R h hx)]
        simp only [map_zero]
    refine congrArg Cx.ccl (Subtype.ext (LinearMap.ext fun t => ?_))
    refine T_ind ((pr f.val g.val).comp
      (TensorProduct.map (push R φ).toLinearMap (push R φ).toLinearMap))
      (pr (f.val.comp ((pushHom h).f p)) (g.val.comp ((pushHom h).f q)))
      (fun k m _ a ha b hb => ?_) t.property
    change f.val (proj R K p (push R φ a)) * g.val (proj R K q (push R φ b)) = _
    rw [pro f.val ha, pro g.val hb]; rfl
  rw [prod_tens, ← Cx.Hom.onHC_comp, same, Cx.Hom.onHC_comp, pull]
  rfl
end comparison

/-- top.cohomology.cup.proof. For all directions `o` of the edges that order the vertices of each
simplex: the formula for the product, (a) its coboundary, the associative law for cochains and for
classes and the unit, (b) the independence of the directions and the rule for exchanging the
factors, (c) the compatibility with simplicial maps, for any directions on both complexes. -/
theorem cup_product (R : Type) [CommRing R] (K : Complex V) (o : Directions K) :
    (∀ {p q n : ℕ} (e : p + q = n) (f : (chains R K).Co p) (g : (chains R K).Co q) (l : List V)
      (hl : l.length = n+1) (hK : l.toFinset ∈ K.faces), l.Pairwise o.lt →
      cup o e f g (sx R l hl hK) =
        f (sx R (l.take (p+1)) (by rw [List.length_take]; omega)
          (sub_face (List.take_sublist _ _) hK)) *
        g (sx R (l.drop p) (by rw [List.length_drop]; omega)
          (sub_face (List.drop_sublist _ _) hK))) ∧
    (∀ {p q n : ℕ} (e : p + q = n) (f : (chains R K).Co p) (g : (chains R K).Co q),
      (chains R K).δ n (cup o e f g) =
        cup o (show (p+1) + q = n+1 by omega) ((chains R K).δ p f) g +
        (-1 : R)^p • cup o (show p + (q+1) = n+1 by omega) f ((chains R K).δ q g)) ∧
    (∀ {p q r m k n : ℕ} (e₁ : p + q = m) (e₂ : m + r = n) (e₃ : q + r = k) (e₄ : p + k = n)
      (f : (chains R K).Co p) (g : (chains R K).Co q) (h : (chains R K).Co r),
      cup o e₂ (cup o e₁ f g) h = cup o e₄ f (cup o e₃ g h)) ∧
    (∀ {p q n : ℕ} (e : p + q = n) (f : (chains R K).ZC p) (g : (chains R K).ZC q),
      ∃ h : cup o e f.val g.val ∈ (chains R K).ZC n,
        prod o e (Cx.ccl f) (Cx.ccl g) = Cx.ccl ⟨cup o e f.val g.val, h⟩) ∧
    (∀ {p q r m k n : ℕ} (e₁ : p + q = m) (e₂ : m + r = n) (e₃ : q + r = k) (e₄ : p + k = n)
      (x : (chains R K).HC p) (y : (chains R K).HC q) (z : (chains R K).HC r),
      prod o e₂ (prod o e₁ x y) z = prod o e₄ x (prod o e₃ y z)) ∧
    (∃ u : (chains R K).ZC 0, (∀ v hv, u.val (sx R [v] rfl hv) = 1) ∧
      ∀ {n : ℕ} (e : 0 + n = n) (e' : n + 0 = n) (x : (chains R K).HC n),
        prod o e (Cx.ccl u) x = x ∧ prod o e' x (Cx.ccl u) = x) ∧
    (∀ (o' : Directions K) {p q n : ℕ} (e : p + q = n), prod (R := R) o e = prod o' e) ∧
    (∀ {p q n : ℕ} (e : p + q = n) (e' : q + p = n) (x : (chains R K).HC p)
      (y : (chains R K).HC q), prod o e' y x = (-1 : R)^(p*q) • prod o e x y) ∧
    (∀ {W : Type} [Finite W] [DecidableEq W] (L : Complex W) (φ : W → V) (h : IsMap L K φ)
      (o' : Directions L) {p q n : ℕ} (e : p + q = n) (x : (chains R K).HC p)
      (y : (chains R K).HC q),
      (pushHom h).onHC n (prod o e x y) =
        prod o' e ((pushHom h).onHC p x) ((pushHom h).onHC q y)) :=
  ⟨cup_apply o, leibniz o, assoc o, fun e f g => ⟨cup_cocycle o e f.property g.property, rfl⟩,
    prod_assoc o, ⟨⟨unit R K, unit_cocycle⟩, fun v hv => unit_vertex v rfl hv,
      fun e e' x => ⟨one_prod o e x, prod_one o e' x⟩⟩,
    fun o' _ _ _ e => independent o o' e, exchange o, fun _ _ h o' _ _ _ e => natural h o o' e⟩

end Arche.Lessons.SimplicialCohomology.Cup
