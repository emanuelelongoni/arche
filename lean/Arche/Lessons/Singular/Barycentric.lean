import Mathlib
import Arche.Lessons.Singular.Simplicial

/-! The barycentric subdivision `K'` and the isomorphism `λ_* : H(K') → H(K)`
(top.cohomology.subdivision), for the proof of top.cohomology.duality-all-dimensions. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Barycentric
open Pairs Theta Arche.Lessons.Singular.Simplicial Function
open Arche.Lessons.Simplicial.Chains (Complex simplex E d word vtx basis canonical d_join d_one
  d_mem join_mem IsMap)
open Arche.Lessons.Simplicial.Boundary (supports monoC preserves commuteWord onWord)
variable {R : Type} [CommRing R] {V : Type} [Fintype V] [LinearOrder V]

/-- The vertices of the subdivision: sets of vertices, with some linear order. -/
def Fl (V : Type) := Colex (Finset V)
def mk (s : Finset V) : Fl V := toColex s
def un (σ : Fl V) : Finset V := ofColex σ
instance : LinearOrder (Fl V) := inferInstanceAs (LinearOrder (Colex (Finset V)))
instance : Fintype (Fl V) := Fintype.ofEquiv (Finset V) ⟨mk,un,fun _ => rfl,fun _ => rfl⟩
@[simp] lemma un_mk (s : Finset V) : un (mk s) = s := rfl
@[simp] lemma mk_un (σ : Fl V) : mk (un σ) = σ := rfl

lemma basis_empty (U : Type) [Fintype U] [LinearOrder U] : basis R (∅ : Finset U) = 1 := by
  rw [basis_list (k := 0) rfl]; simp [word]

/-- The subdivision `K'`: sets of nonempty simplices of `K` any two of which are nested. -/
def bar (K : Complex V) : Complex (Fl V) where
  faces := {c | (∀ σ ∈ c, un σ ∈ K.faces ∧ (un σ).Nonempty) ∧
    ∀ σ ∈ c, ∀ τ ∈ c, un σ ⊆ un τ ∨ un τ ⊆ un σ}
  empty := ⟨fun _ h => by simp at h,fun _ h => by simp at h⟩
  down := fun h g => ⟨fun σ hσ => h.1 σ (g hσ),fun σ hσ τ hτ => h.2 σ (g hσ) τ (g hτ)⟩

lemma bar_mono {K L : Complex V} (h : L.faces ⊆ K.faces) : (bar L).faces ⊆ (bar K).faces :=
  fun _ g => ⟨fun σ hσ => ⟨h (g.1 σ hσ).1,(g.1 σ hσ).2⟩,g.2⟩

/-- The largest member of a nested set. -/
def big (c : Finset (Fl V)) : Finset V := c.sup fun σ => un σ
lemma le_big {c : Finset (Fl V)} {σ : Fl V} (h : σ ∈ c) : un σ ⊆ big c :=
  Finset.le_sup (f := fun σ : Fl V => un σ) h
lemma big_mono {c e : Finset (Fl V)} (h : c ⊆ e) : big c ⊆ big e := Finset.sup_mono h

lemma big_mem {K : Complex V} {c : Finset (Fl V)} (hc : c ∈ (bar K).faces) (h : c.Nonempty) :
    ∃ σ ∈ c, un σ = big c := by
  obtain ⟨σ,hσ,hm⟩ := Finset.exists_max_image c (fun σ => (un σ).card) h
  refine ⟨σ,hσ,Finset.Subset.antisymm (le_big hσ) (Finset.sup_le fun τ hτ => ?_)⟩
  rcases hc.2 σ hσ τ hτ with g|g
  · exact (Finset.eq_of_subset_of_card_le g (hm τ hτ)).symm.subset
  · exact g

/-- The subdivision of a simplex is a cone with the apex `s`. -/
lemma bar_cone {s : Finset V} (h : s.Nonempty) (k : ℕ) :
    Subsingleton (H (sc R (bar (simplex s))) (none _) k) := by
  refine apex_zero (K := bar (simplex s)) (a := mk s) (fun t ht => ⟨fun σ hσ => ?_,fun σ hσ τ hτ => ?_⟩) k
  · rcases Finset.mem_insert.mp hσ with rfl|g
    · exact ⟨Finset.Subset.refl _,h⟩
    · exact ht.1 σ g
  · rcases Finset.mem_insert.mp hσ with rfl|g <;> rcases Finset.mem_insert.mp hτ with rfl|g'
    · exact .inl (Finset.Subset.refl _)
    · exact .inr (ht.1 τ g').1
    · exact .inl (ht.1 σ g).1
    · exact ht.2 σ g τ g'

/-! ### The map `S` -/
variable (R V) in
/-- `S(s) = s * S(∂s)`. -/
def sd : ∀ _ : ℕ, E R V →ₗ[R] E R (Fl V)
  | 0 => (basis R).constr R fun s => if s.card = 0 then 1 else 0
  | k+1 => (basis R).constr R fun s =>
      if s.card = k+1 then vtx R (mk s) * sd k (d R (basis R s)) else 0

lemma sd_zero {s : Finset V} (h : s.card = 0) : sd R V 0 (basis R s) = 1 := by
  rw [sd,Module.Basis.constr_basis,ite_eq_left h]
lemma sd_succ {k : ℕ} {s : Finset V} (h : s.card = k+1) :
    sd R V (k+1) (basis R s) = vtx R (mk s) * sd R V k (d R (basis R s)) := by
  rw [sd,Module.Basis.constr_basis,ite_eq_left h]
lemma sd_other {k : ℕ} {s : Finset V} (h : s.card ≠ k) : sd R V k (basis R s) = 0 := by
  cases k <;> rw [sd,Module.Basis.constr_basis,ite_eq_right h]

/-- The boundary of a simplex with `j + 1` corners is a sum of simplices with `j` corners. -/
lemma d_basis {s : Finset V} {j : ℕ} (h : s.card = j+1) :
    d R (basis R s) ∈ (sc R (simplex s)).S j :=
  (sc R (simplex s)).cl j _ (basis_sc (Finset.Subset.refl s) h)
lemma d_empty {s : Finset V} (h : s.card = 0) : d R (basis R s) = 0 := by
  rw [Finset.card_eq_zero.mp h,basis_list (k := 0) rfl]; simp [word]
lemma ddE (x : E R V) : d R (d R x) = 0 := (Amb R V).dd 0 x

theorem sd_bd (k : ℕ) (x : E R V) : d R (sd R V (k+1) x) = sd R V k (d R x) := by
  refine LinearMap.congr_fun (f := d R ∘ₗ sd R V (k+1)) (g := sd R V k ∘ₗ d R) ?_ x
  induction k with
  | zero =>
    refine (basis R).ext fun s => ?_
    simp only [LinearMap.comp_apply]
    by_cases h : s.card = 1
    · rw [sd_succ h,d_join]
      have : d R (sd R V 0 (d R (basis R s))) = 0 := by
        refine sc_eq (f := d R ∘ₗ sd R V 0) (g := 0) (fun t _ hk => ?_) _ (d_basis h)
        simp [sd_zero hk]
      rw [this,mul_zero,sub_zero]
    · rw [sd_other h,map_zero]
      rcases hs : s.card with _|j
      · rw [d_empty hs,map_zero]
      · exact (sc_eq (f := sd R V 0) (g := 0) (fun t _ hk => sd_other (by omega)) _
          (d_basis hs)).symm
  | succ k ih =>
    refine (basis R).ext fun s => ?_
    simp only [LinearMap.comp_apply]
    by_cases h : s.card = k+2
    · have := LinearMap.congr_fun ih (d R (basis R s))
      change d R (sd R V (k+1) (d R (basis R s))) = sd R V k (d R (d R (basis R s))) at this
      rw [ddE,map_zero] at this
      rw [sd_succ h,d_join,this,mul_zero,sub_zero]
    · rw [sd_other h,map_zero]
      rcases hs : s.card with _|j
      · rw [d_empty hs,map_zero]
      · exact (sc_eq (f := sd R V (k+1)) (g := 0) (fun t _ hk => sd_other (by omega)) _
          (d_basis hs)).symm

variable (R V) in
def Sd : Hom (Amb R V) (Amb R (Fl V)) := ⟨sd R V,sd_bd⟩

/-- `S` sends a simplex on `s` into the subdivision of `s`. -/
lemma sd_carry : ∀ (k : ℕ) (s : Finset V), s.card = k →
    sd R V k (basis R s) ∈ (sc R (bar (simplex s))).S k := by
  intro k
  induction k with
  | zero =>
    intro s h
    rw [sd_zero h]
    rw [← basis_empty (Fl V)]
    exact basis_sc (bar (simplex s)).empty Finset.card_empty
  | succ k ih =>
    intro s h
    rw [sd_succ h]
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    have : sd R V k (d R (basis R s)) ∈ (sc R (bar (simplex s))).S k :=
      sc_into (f := sd R V k) (fun t ht hk => sc_mono (bar_mono fun _ g =>
        Finset.Subset.trans g ht) k (ih t hk)) _ (d_basis h)
    refine join_mem R (K := bar (simplex s)) (L := bar (simplex s)) (mk s)
      (fun t ht _ => ⟨fun σ hσ => ?_,fun σ hσ τ hτ => ?_⟩) this
    · rcases Finset.mem_insert.mp hσ with rfl|g
      · exact ⟨Finset.Subset.refl _,hs⟩
      · exact ht.1 σ g
    · rcases Finset.mem_insert.mp hσ with rfl|g <;> rcases Finset.mem_insert.mp hτ with rfl|g'
      · exact .inl (Finset.Subset.refl _)
      · exact .inr (ht.1 τ g').1
      · exact .inl (ht.1 σ g).1
      · exact ht.2 σ g τ g'

lemma sd_into (K : Complex V) : Into (Sd R V) (sc R K) (sc R (bar K)) := fun k =>
  sc_into (f := sd R V k) fun t ht hk => sc_mono (bar_mono fun _ g => K.down ht g) k (sd_carry k t hk)

/-! ### The map `λ` -/
variable [Nonempty V]
/-- The last vertex of a simplex. -/
def last (σ : Fl V) : V :=
  if h : (un σ).Nonempty then (un σ).max' h else Classical.arbitrary V
lemma last_mem {σ : Fl V} (h : (un σ).Nonempty) : last σ ∈ un σ := by
  rw [last,dite_eq_left h]; exact Finset.max'_mem _ h

lemma last_big {K : Complex V} {c : Finset (Fl V)} (hc : c ∈ (bar K).faces) :
    c.image last ⊆ big c := by
  intro v hv
  obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp hv
  exact le_big hσ (last_mem (hc.1 σ hσ).2)

lemma last_map (K : Complex V) : IsMap (bar K) K last := fun c hc => by
  rcases c.eq_empty_or_nonempty with rfl|h
  · simpa using K.empty
  · obtain ⟨σ,hσ,e⟩ := big_mem hc h
    exact K.down (hc.1 σ hσ).1 ((last_big hc).trans e.symm.subset)

/-- `λ_*` and `S` are inverse to each other on homology, for ordinary and reduced homology. -/
theorem last_bij (K : Complex V) (Q : Sub (Amb R V)) (Q' : Sub (Amb R (Fl V)))
    (hQ : (Q = none _ ∧ Q' = none _) ∨ (Q = sc R (pt V) ∧ Q' = sc R (pt (Fl V))))
    (iQ : Into (star R (last (V := V))) Q' Q) (k : ℕ) :
    Bijective (map (star R last) (star_into (last_map K)) iQ k) := by
  have ptE (x : E R V) (k) (hx : x ∈ (sc R (pt V)).S k) : sd R V k x ∈ (sc R (pt (Fl V))).S k := by
    cases k with
    | zero => rw [pt_low (bar K)]; exact sd_into K 0 x (sc_mono (pt_le K) 0 hx)
    | succ k =>
      obtain rfl : x = 0 := (Submodule.mem_bot R).mp ((pt_high (R := R) (V := V) k).le hx)
      exact (congrArg (· ∈ _) (map_zero (sd R V (k+1)))).mpr (Submodule.zero_mem _)
  have sQ : Into (Sd R V) Q Q' := by
    rcases hQ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · intro k x hx
      rw [show x = 0 from (Submodule.mem_bot R).mp hx]
      exact (congrArg (· ∈ _) (map_zero ((Sd R V).f k))).mpr (Submodule.zero_mem _)
    · exact fun k x hx => ptE x k hx
  -- The carriers of the two homotopies respect the part that is divided out.
  have cQ {U : Type} [Fintype U] [LinearOrder U] (K : Complex U) (F : Finset U → Sub (Amb R U))
      (hF : F ∅ ≤ sc R (pt U)) (T : Sub (Amb R U)) (hT : T = none _ ∨ T = sc R (pt U)) :
      ∀ k h, Carried F K k h → ∀ x ∈ T.S k, h x ∈ T.S (k+1) := by
    intro k h c x hx
    rcases hT with rfl|rfl
    · rw [show x = 0 from (Submodule.mem_bot R).mp hx]
      exact (congrArg (· ∈ _) (map_zero h)).mpr (Submodule.zero_mem _)
    · refine sc_into (f := h) (fun t ht hk => ?_) x hx
      obtain rfl : t = ∅ := ht
      exact hF _ (c _ K.empty hk)
  have one : map (comp (star R last) (Sd R V)) (P := sc R K) (P' := sc R K) (Q := Q) (Q' := Q)
      (fun k x g => star_into (last_map K) k _ (sd_into K k x g))
      (fun k x g => iQ k _ (sQ k x g)) k = map (Hom.id _) (into_id (le_refl _)) (into_id (le_refl _)) k := by
    refine carriers' _ _ (K := K) (fun s => sc R (simplex s))
      (fun s t g => sc_mono fun _ u => Finset.Subset.trans u g)
      (fun s _ g k => cone_zero g k) ?_ ?_ ?_ _ _ _ _
      (fun s hs => sc_mono fun _ g => K.down hs g)
      (cQ K _ (sc_mono fun _ g => Finset.subset_empty.mp g) Q (hQ.imp And.left And.left)) k
    · exact fun s _ k hk => star_into (last_map _) k _ (sd_carry k s hk)
    · exact fun s _ k hk => basis_sc (Finset.Subset.refl s) hk
    · change Arche.Lessons.Simplicial.Chains.push R last (sd R V 0 (basis R ∅)) = basis R ∅
      rw [sd_zero rfl,map_one,basis_empty]
  have two : map (comp (Sd R V) (star R last)) (P := sc R (bar K)) (P' := sc R (bar K)) (Q := Q')
      (Q' := Q') (fun k x g => sd_into K k _ (star_into (last_map K) k x g))
      (fun k x g => sQ k _ (iQ k x g)) k =
        map (Hom.id _) (into_id (le_refl _)) (into_id (le_refl _)) k := by
    refine carriers' _ _ (K := bar K) (fun c => sc R (bar (simplex (big c))))
      (fun s t g => sc_mono (bar_mono fun _ u => Finset.Subset.trans u (big_mono g)))
      (fun c hc g k => bar_cone (by
        obtain ⟨σ,hσ,e⟩ := big_mem hc g
        exact e ▸ (hc.1 σ hσ).2) k) ?_ ?_ ?_ _ _ _ _
      (fun c hc => ?_) (cQ (bar K) _ (sc_mono fun c g => ?_) Q' (hQ.imp And.right And.right)) k
    · intro c hc k hk
      refine sd_into (simplex (big c)) k _ ?_
      have : IsMap (simplex c) (simplex (big c)) last := fun t ht =>
        Finset.Subset.trans (Finset.image_subset_image ht) (last_big hc)
      exact star_into this k _ (basis_sc (Finset.Subset.refl c) hk)
    · exact fun c hc k hk => basis_sc ⟨fun σ hσ => ⟨le_big hσ,(hc.1 σ hσ).2⟩,hc.2⟩ hk
    · change sd R V 0 (Arche.Lessons.Simplicial.Chains.push R last (basis R ∅)) = basis R ∅
      rw [basis_empty,map_one,← basis_empty V,sd_zero rfl]
    · rcases c.eq_empty_or_nonempty with rfl|g
      · exact sc_mono (bar_mono fun t ht => K.down K.empty ht)
      · obtain ⟨σ,hσ,e⟩ := big_mem hc g
        exact sc_mono (bar_mono fun t ht => K.down (hc.1 σ hσ).1 (Finset.Subset.trans ht e.symm.subset))
    · refine Set.mem_singleton_iff.mpr (Finset.eq_empty_of_forall_notMem fun σ hσ => ?_)
      exact (g.1 σ hσ).2.ne_empty (Finset.subset_empty.mp (g.1 σ hσ).1)
  refine bijective_iff_has_inverse.mpr ⟨map (Sd R V) (sd_into K) sQ k,fun x => ?_,fun x => ?_⟩
  · have := LinearMap.congr_fun two x
    obtain ⟨z,hz,rfl⟩ := rep x
    exact this
  · have := LinearMap.congr_fun one x
    obtain ⟨z,hz,rfl⟩ := rep x
    exact this

lemma last_pt : Into (star R (last (V := V))) (sc R (pt (Fl V))) (sc R (pt V)) :=
  star_into fun t ht => by obtain rfl : t = ∅ := ht; simp [pt]
end Arche.Lessons.Singular.Barycentric
