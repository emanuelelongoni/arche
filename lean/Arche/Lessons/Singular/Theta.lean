import Mathlib
import Arche.Lessons.Singular.Space

/-! The chain map `θ` from simplicial to singular chains, and the comparison of two chain maps
that respect acyclic carriers (top.cohomology.carriers), for top.singular.simplicial.proof. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Theta
open Pairs Chains Space Arche.Lessons.Singular.Small Function
open Arche.Lessons.Simplicial.Chains (Complex simplex E d word vtx basis canonical d_join d_one
  d_mem join_mem span_faces Face basis_mem IsMap)
open Arche.Lessons.Simplicial.Boundary (supports monoC)
variable {R : Type} [CommRing R] {V : Type} [Fintype V] [LinearOrder V]

local notation "SC" => Arche.Lessons.Simplicial.Chains.C

/-- The chains of all finite sets of vertices, with the empty set for the augmentation. -/
def Amb (R : Type) [CommRing R] (V : Type) [Fintype V] [LinearOrder V] : Cx.{0} R :=
  ⟨fun _ => E R V,fun _ => d R,fun _ x => CliffordAlgebra.contractLeft_contractLeft _ x⟩

variable (R) in
/-- The chains `C(K)` with `k` corners, as a subcomplex. For the complex `{∅}` this is the module
`R` of index `0`. So the homology of the pair with `{∅}` is the ordinary homology of `K`. -/
def sc (K : Complex V) : Sub (Amb R V) :=
  ⟨fun k => SC R K k,fun _ _ h => d_mem R h⟩

lemma sc_mono {K L : Complex V} (h : L.faces ⊆ K.faces) : sc R L ≤ sc R K := fun _ => monoC h

lemma sc_span (K : Complex V) (k : ℕ) : (sc R K).S k =
    Submodule.span R (basis R '' {t | t ∈ K.faces ∧ t.card = k}) := by
  change SC R K k = _
  rw [← span_faces]
  congr 1
  ext y
  exact ⟨by rintro ⟨a,rfl⟩; exact ⟨_,a.property,rfl⟩,by rintro ⟨a,h,rfl⟩; exact ⟨⟨a,h⟩,rfl⟩⟩

/-- A linear map sends `C(K)` into a submodule if the simplices go there. -/
lemma sc_into {M : Type*} [AddCommGroup M] [Module R M] {K : Complex V} {k : ℕ}
    {f : E R V →ₗ[R] M} {S : Submodule R M}
    (h : ∀ t ∈ K.faces, t.card = k → f (basis R t) ∈ S) : ∀ x ∈ (sc R K).S k, f x ∈ S := by
  intro x hx
  rw [sc_span] at hx
  refine (Submodule.span_le (p := S.comap f)).mpr ?_ hx
  rintro _ ⟨t,ht,rfl⟩
  exact h t ht.1 ht.2

/-- Two linear maps agree on `C(K)` if they agree on simplices. -/
lemma sc_eq {M : Type*} [AddCommGroup M] [Module R M] {K : Complex V} {k : ℕ}
    {f g : E R V →ₗ[R] M} (h : ∀ t ∈ K.faces, t.card = k → f (basis R t) = g (basis R t)) :
    ∀ x ∈ (sc R K).S k, f x = g x := by
  intro x hx
  have := sc_into (f := f - g) (S := ⊥) (fun t ht hk => (Submodule.mem_bot R).mpr
    (sub_eq_zero.mpr (h t ht hk))) x hx
  exact sub_eq_zero.mp ((Submodule.mem_bot R).mp this)

lemma basis_sc {K : Complex V} {t : Finset V} {k : ℕ} (h : t ∈ K.faces) (hk : t.card = k) :
    basis R t ∈ (sc R K).S k := by subst hk; exact basis_mem R h

/-! ### The boundary of an ordered simplex -/
lemma d_list : ∀ {k : ℕ} (f : Fin (k+1) → V), d R (word R (List.ofFn f)) =
    ∑ i : Fin (k+1), (-1 : R)^(i:ℕ) • word R (List.ofFn (f ∘ i.succAbove)) := by
  intro k
  induction k with
  | zero =>
    intro f
    have := d_join R (f 0) (1 : E R V)
    rw [d_one,mul_zero,sub_zero,mul_one] at this
    simp [word,this]
  | succ k ih =>
    intro f
    rw [List.ofFn_succ,word,d_join,ih,Fin.sum_univ_succ (n := k+1)
      (fun i => (-1 : R)^(i:ℕ) • word R (List.ofFn (f ∘ i.succAbove))),Finset.mul_sum,sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · simp only [Fin.val_zero,pow_zero,one_smul]; rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ,pow_succ,mul_neg_one,neg_smul,mul_smul_comm]
      congr 2
      rw [List.ofFn_succ (f := f ∘ i.succ.succAbove),word]
      congr 3
      · funext j; simp

lemma basis_list {s : Finset V} {k : ℕ} (h : s.card = k) :
    basis R s = word R (List.ofFn (s.orderEmbOfFin h)) := by subst h; exact canonical R s

/-! ### The map `θ` -/
/-- A vertex as a point of the space. -/
def vertex (v : V) : full V :=
  ⟨Pi.single v 1,fun j => by by_cases h : j = v <;> simp [h],by simp⟩

/-- The affine simplex with the corners `v_0, v_1, …`. -/
def ray {k : ℕ} (f : Fin k → V) : C(Δ k,full V) := aff convex_full (vertex ∘ f)

lemma ray_supp {k : ℕ} (f : Fin k → V) (t : Δ k) {v : V} (h : v ∈ supp (ray f t)) :
    v ∈ Set.range f := by
  by_contra g
  rw [mem_supp] at h
  have : (ray f t).1 v = 0 := by
    simp only [ray,aff,ContinuousMap.coe_mk,Finset.sum_apply,Pi.smul_apply,comp_apply,vertex,
      smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Pi.single_eq_of_ne (fun e => g ⟨i,e.symm⟩),mul_zero]
  exact h.ne' this

variable (R V) in
/-- `θ` sends the simplex `v_0 < … < v_n` to the affine simplex with these corners. -/
def θ (k : ℕ) : E R V →ₗ[R] (C(Δ k,full V) →₀ R) :=
  (basis R).constr R fun s =>
    if h : s.card = k then Finsupp.single (ray (s.orderEmbOfFin h)) 1 else 0

lemma θ_basis {k : ℕ} {s : Finset V} (h : s.card = k) :
    θ R V k (basis R s) = Finsupp.single (ray (s.orderEmbOfFin h)) 1 := by
  rw [θ,Module.Basis.constr_basis,dite_eq_left h]
lemma θ_other {k : ℕ} {s : Finset V} (h : s.card ≠ k) : θ R V k (basis R s) = 0 := by
  rw [θ,Module.Basis.constr_basis,dite_eq_right h]

lemma θ_list {k : ℕ} (f : Fin k → V) (hf : StrictMono f) :
    θ R V k (word R (List.ofFn f)) = Finsupp.single (ray f) 1 := by
  have h : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hf.injective,Finset.card_univ,Fintype.card_fin]
  have e : f = (Finset.univ.image f).orderEmbOfFin h :=
    Finset.orderEmbOfFin_unique h (fun x => Finset.mem_image_of_mem f (Finset.mem_univ x)) hf
  have := θ_basis (R := R) h
  rwa [basis_list h,← e] at this

/-- `θ` commutes with the boundaries. -/
theorem θ_bd (k : ℕ) (x : E R V) :
    bd R (full V) k (θ R V (k+1) x) = θ R V k (d R x) := by
  refine LinearMap.congr_fun (f := bd R _ k ∘ₗ θ R V (k+1)) (g := θ R V k ∘ₗ d R)
    ((basis R).ext fun s => ?_) x
  simp only [LinearMap.comp_apply]
  by_cases h : s.card = k+1
  · rw [θ_basis h,bd_single,basis_list h,d_list,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,θ_list _ ((s.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove i)),
      ray,aff_face]
    rfl
  · rw [θ_other h,map_zero]
    rcases hs : s.card with _|j
    · rw [Finset.card_eq_zero.mp hs,basis_list (k := 0) rfl]
      simp [word]
    · rw [basis_list hs,d_list,map_sum]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      have hf := (s.orderEmbOfFin hs).strictMono.comp (Fin.strictMono_succAbove i)
      rw [map_smul]
      have hc : (Finset.univ.image (s.orderEmbOfFin hs ∘ i.succAbove)).card = j := by
        rw [Finset.card_image_of_injective _ hf.injective,Finset.card_univ,Fintype.card_fin]
      have e : s.orderEmbOfFin hs ∘ i.succAbove = _ := Finset.orderEmbOfFin_unique hc
        (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)) hf
      rw [e,← basis_list hc,θ_other (by omega),smul_zero]

variable (R V) in
/-- `θ` as a map of complexes. -/
def Th : Hom (Amb R V) (Sing R (full V)) := ⟨θ R V,θ_bd⟩

/-- `θ` maps `C(K)` into `C(|K|)`. -/
lemma θ_into (K : Complex V) : Into (Th R V) (sc R K) (within R (sp K)) := fun k =>
  sc_into (f := θ R V k) fun t ht hk => by
    rw [θ_basis hk]
    refine Finsupp.single_mem_supported R _ fun a => K.down ht fun v hv => ?_
    obtain ⟨i,rfl⟩ := ray_supp _ _ hv
    exact Finset.orderEmbOfFin_mem t hk i

/-! ### Acyclic carriers -/
section carriers
variable {D : Cx.{0} R} (f g : Hom (Amb R V) D) {K : Complex V} (F : Finset V → Sub D)
  (mono : ∀ s t, t ⊆ s → F t ≤ F s)
  (acyclic : ∀ s ∈ K.faces, s.Nonempty → ∀ k, Subsingleton (H (F s) (none D) k))
  (hf : ∀ s ∈ K.faces, ∀ k, s.card = k → f.f k (basis R s) ∈ (F s).S k)
  (hg : ∀ s ∈ K.faces, ∀ k, s.card = k → g.f k (basis R s) ∈ (F s).S k)
  (h₀ : f.f 0 (basis R (∅ : Finset V)) = g.f 0 (basis R (∅ : Finset V)))

/-- The map `h` respects the carriers in one degree. -/
def Carried (K : Complex V) (k : ℕ) (h : E R V →ₗ[R] D.M (k+1)) :=
  ∀ s ∈ K.faces, s.card = k → h (basis R s) ∈ (F s).S (k+1)

include mono acyclic hf hg in
/-- One more degree: the chain `f(s) - g(s) - h(∂s)` is a cycle in `F s`, so it is a boundary. -/
lemma extend {k : ℕ} {h : E R V →ₗ[R] D.M (k+1)} (c : Carried F K k h)
    (hh : ∀ x ∈ (sc R K).S k, d R x = 0 → D.d k (h x) = f.f k x - g.f k x) :
    ∃ h' : E R V →ₗ[R] D.M (k+2), Carried F K (k+1) h' ∧
      ∀ x ∈ (sc R K).S (k+1), D.d (k+1) (h' x) + h (d R x) = f.f (k+1) x - g.f (k+1) x := by
  have ex (s : Finset V) : ∃ y : D.M (k+2), s ∈ K.faces → s.card = k+1 → y ∈ (F s).S (k+2) ∧
      D.d (k+1) y = f.f (k+1) (basis R s) - g.f (k+1) (basis R s) - h (d R (basis R s)) := by
    by_cases hs : s ∈ K.faces ∧ s.card = k+1
    · obtain ⟨hs,hk⟩ := hs
      have ds : d R (basis R s) ∈ (sc R (simplex s)).S k :=
        (sc R (simplex s)).cl k _ (basis_sc (Finset.Subset.refl s) hk)
      have dd : d R (d R (basis R s)) = 0 := (Amb R V).dd 0 _
      have cm : f.f (k+1) (basis R s) - g.f (k+1) (basis R s) - h (d R (basis R s)) ∈
          Z (F s) (none D) (k+1) := by
        refine ⟨Submodule.sub_mem _ (Submodule.sub_mem _ (hf s hs _ hk) (hg s hs _ hk)) ?_,?_⟩
        · exact sc_into (f := h) (fun t ht hc => mono s t ht _ (c t (K.down hs ht) hc)) _ ds
        · refine (Submodule.mem_bot R).mpr ?_
          have e₁ : D.d k (f.f (k+1) (basis R s)) = f.f k (d R (basis R s)) := f.comm k _
          have e₂ : D.d k (g.f (k+1) (basis R s)) = g.f k (d R (basis R s)) := g.comm k _
          rw [map_sub,map_sub,e₁,e₂,hh _ (sc_mono (fun _ g => K.down hs g) k ds) dd]
          exact sub_self _
      have := acyclic s hs (Finset.card_pos.mp (by omega)) (k+1)
      obtain ⟨y,hy,q,hq,e⟩ := mem_B.mp ((cls_zero cm).mp (Subsingleton.elim _ _))
      rw [(Submodule.mem_bot R).mp hq,add_zero] at e
      exact ⟨y,fun _ _ => ⟨hy,e⟩⟩
    · exact ⟨0,fun a b => (hs ⟨a,b⟩).elim⟩
  choose y hy using ex
  refine ⟨(basis R).constr R y,fun s hs hk => ?_,?_⟩
  · rw [Module.Basis.constr_basis]; exact (hy s hs hk).1
  · refine sc_eq (f := D.d (k+1) ∘ₗ (basis R).constr R y + h ∘ₗ d R)
      (g := f.f (k+1) - g.f (k+1)) fun s hs hk => ?_
    simp only [LinearMap.add_apply,LinearMap.comp_apply,Module.Basis.constr_basis]
    rw [(hy s hs hk).2,sub_add_cancel]
    rfl

include mono acyclic hf hg h₀ in
lemma homotopy (k : ℕ) : ∃ h : E R V →ₗ[R] D.M (k+1), Carried F K k h ∧
    ∀ x ∈ (sc R K).S k, d R x = 0 → D.d k (h x) = f.f k x - g.f k x := by
  induction k with
  | zero =>
    refine ⟨0,fun _ _ _ => Submodule.zero_mem _,fun x hx _ => ?_⟩
    have := sc_eq (f := f.f 0) (g := g.f 0) (fun t _ hk => by
      rw [Finset.card_eq_zero.mp hk]; exact h₀) x hx
    change D.d 0 (0 : D.M 1) = _
    rw [map_zero]
    exact (sub_eq_zero.mpr this).symm
  | succ k ih =>
    obtain ⟨h,c,hh⟩ := ih
    obtain ⟨h',c',hh'⟩ := extend f g F mono acyclic hf hg c hh
    exact ⟨h',c',fun x hx e => by rw [← hh' x hx,e,map_zero,add_zero]⟩

include mono acyclic hf hg h₀ in
/-- Two chain maps with the same acyclic carriers agree on the homology modulo a subcomplex `Q₀`
that the maps with these carriers send into `Q`. -/
theorem carriers' {Q₀ : Sub (Amb R V)} {P Q : Sub D}
    (fP : Into f (sc R K) P) (fQ : Into f Q₀ Q) (gP : Into g (sc R K) P)
    (gQ : Into g Q₀ Q) (hP : ∀ s ∈ K.faces, F s ≤ P)
    (hQ : ∀ k h, Carried F K k h → ∀ x ∈ Q₀.S k, h x ∈ Q.S (k+1))
    (k : ℕ) : map f fP fQ k = map g gP gQ k := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,hz,rfl⟩ := rep x
  refine (cls_eq _ _).mpr ?_
  cases k with
  | zero =>
    have := sc_eq (f := f.f 0) (g := g.f 0) (fun t _ hk => by
      rw [Finset.card_eq_zero.mp hk]; exact h₀) z hz
    exact (congrArg (· ∈ B P Q 0) (sub_eq_zero.mpr this)).mpr (Submodule.zero_mem _)
  | succ k =>
    obtain ⟨h,c,hh⟩ := homotopy f g F mono acyclic hf hg h₀ k
    obtain ⟨h',c',hh'⟩ := extend f g F mono acyclic hf hg c hh
    exact mem_B.mpr ⟨h' z,sc_into (f := h') (fun s hs hk => hP s hs _ (c' s hs hk)) z hz.1,
      h (d R z),hQ k h c _ hz.2,hh' z hz.1⟩

include mono acyclic hf hg h₀ in
/-- The same for a pair of complexes. -/
theorem carriers {L : Complex V} (hL : L.faces ⊆ K.faces) {P Q : Sub D}
    (fP : Into f (sc R K) P) (fQ : Into f (sc R L) Q) (gP : Into g (sc R K) P)
    (gQ : Into g (sc R L) Q) (hP : ∀ s ∈ K.faces, F s ≤ P) (hQ : ∀ s ∈ L.faces, F s ≤ Q)
    (k : ℕ) : map f fP fQ k = map g gP gQ k :=
  carriers' f g F mono acyclic hf hg h₀ fP fQ gP gQ hP
    (fun _ h c => sc_into (f := h) fun s hs hk => hQ s hs _ (c s (hL hs) hk)) k
end carriers
end Arche.Lessons.Singular.Theta
