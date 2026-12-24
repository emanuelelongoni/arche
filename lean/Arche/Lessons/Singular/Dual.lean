import Mathlib
import Arche.Lessons.Singular.Contract

/-! The dual pieces `z_σ`, the map `Θ` and the layers of the filtration
(top.cohomology.duality-all-dimensions.proof, Steps 2 to 4). -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Dual
open Pairs Theta Arche.Lessons.Singular.Simplicial Arche.Lessons.Singular.Barycentric
open Arche.Lessons.Singular.Link Arche.Lessons.Singular.Local Arche.Lessons.Singular.Contract Function
open Arche.Lessons.Simplicial.Chains (Complex simplex E d word vtx basis canonical d_join d_one
  d_mem join_mem IsMap ordered ordered_set oriented word_zero)
variable {R : Type} [CommRing R] {V : Type} [Fintype V] [LinearOrder V]
local notation "SC" => Arche.Lessons.Simplicial.Chains.C

variable (R V) in
/-- The coefficient of the empty simplex. -/
def aug : E R V →ₗ[R] R := (basis R).coord ∅
lemma aug_one : aug R V 1 = 1 := by rw [← basis_empty]; simp [aug]
lemma aug_basis {s : Finset V} (h : s ≠ ∅) : aug R V (basis R s) = 0 := by
  simp [aug,h]

/-- `G m S x` is the sum of `[S, S ∪ {w₁}, …, S ∪ {w₁,…,w_m}]` over all sequences, with the
coefficient of `[w₁,…,w_m]` in `x`; see `G_sum`. -/
def G : ℕ → Finset V → E R V →ₗ[R] E R (Fl V)
  | 0,S => (aug R V).smulRight (vtx R (mk S))
  | m+1,S => LinearMap.mulLeft R (vtx R (mk S)) ∘ₗ ∑ w, G m (insert w S) ∘ₗ ct R w
lemma G_zero (S : Finset V) (x : E R V) : G 0 S x = aug R V x • vtx R (mk S) := rfl
lemma G_succ (m : ℕ) (S : Finset V) (x : E R V) :
    G (m+1) S x = vtx R (mk S) * ∑ w, G m (insert w S) (ct R w x) := by
  simp [G,Finset.mul_sum]

/-- The increasing sequence of sets that begins with `S` and takes in the members of a list. -/
def flag : Finset V → List V → List (Fl V)
  | S,[] => [mk S]
  | S,a :: l => mk S :: flag (insert a S) l

/-- The explicit sum in the definition of `z_σ`. -/
theorem G_sum (m : ℕ) (S : Finset V) (x : E R V) : G m S x =
    ∑ f : Fin m → V, aug R V (cs x (word R (List.ofFn f))) • word R (flag S (List.ofFn f)) := by
  induction m generalizing S x with
  | zero => simp [G_zero,word,flag,cs_one]
  | succ m ih =>
    rw [G_succ,← (Fin.consEquiv fun _ => V).sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ih,Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [Fin.consEquiv,List.ofFn_succ,word,flag,cs_mul,cs_vtx]

/-- The boundary of a dual piece: the terms in which a later vertex is left out cancel. -/
theorem G_bd (m : ℕ) (S : Finset V) (x : E R V) (hx : d R x = 0) :
    d R (G (m+1) S x) = ∑ w, G m (insert w S) (ct R w x) := by
  induction m generalizing S x with
  | zero =>
    rw [G_succ,d_join,map_sum]
    have : ∑ w, d R (G 0 (insert w S) (ct R w x)) = 0 := by
      have e (w : V) : d R (G 0 (insert w S) (ct R w x)) = aug R V (ct R w x) • (1 : E R (Fl V)) := by
        rw [G_zero,map_smul]
        have := d_join R (mk (insert w S)) (1 : E R (Fl V))
        rw [d_one,mul_zero,sub_zero,mul_one] at this
        rw [this]
      rw [Finset.sum_congr rfl fun w _ => e w,← Finset.sum_smul,← map_sum,← d_sum,hx,map_zero,
        zero_smul]
    rw [this,mul_zero,sub_zero]
  | succ m ih =>
    rw [G_succ,d_join,map_sum]
    have : ∑ w, d R (G (m+1) (insert w S) (ct R w x)) = 0 := by
      rw [Finset.sum_congr rfl fun w _ => ih (insert w S) _ (by rw [ct_d,hx,map_zero,neg_zero]),
        ← Finset.sum_product']
      refine Finset.sum_involution (fun p _ => (p.2,p.1)) (fun p _ => ?_) (fun p _ h g => h ?_)
        (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩) (fun _ _ => rfl)
      · rw [Finset.insert_comm,ct_comm p.2 p.1,map_neg,neg_add_cancel]
      · have : p.2 = p.1 := congrArg Prod.fst g
        rw [this,ct_sq,map_zero]
    rw [this,mul_zero,sub_zero]

/-! ### Supports -/
/-- The simplices of `K'` with all vertices above `S`: the piece `D(S)`. -/
def cov (K : Complex V) (S : Finset V) : Complex (Fl V) where
  faces := {c | c ∈ (bar K).faces ∧ ∀ σ ∈ c, S ⊆ un σ}
  empty := ⟨(bar K).empty,by simp⟩
  down := fun h g => ⟨(bar K).down h.1 g,fun σ hσ => h.2 σ (g hσ)⟩

lemma cov_insert {K : Complex V} {S : Finset V} (hS : S ∈ K.faces) (ne : S.Nonempty)
    {c : Finset (Fl V)} (hc : c ∈ (cov K S).faces) : insert (mk S) c ∈ (cov K S).faces := by
  refine ⟨⟨fun σ hσ => ?_,fun σ hσ τ hτ => ?_⟩,fun σ hσ => ?_⟩
  · rcases Finset.mem_insert.mp hσ with rfl|g
    · exact ⟨hS,ne⟩
    · exact hc.1.1 σ g
  · rcases Finset.mem_insert.mp hσ with rfl|g <;> rcases Finset.mem_insert.mp hτ with rfl|g'
    · exact .inl (Finset.Subset.refl _)
    · exact .inl (hc.2 τ g')
    · exact .inr (hc.2 σ g)
    · exact hc.1.2 σ g τ g'
  · rcases Finset.mem_insert.mp hσ with rfl|g
    · exact Finset.Subset.refl _
    · exact hc.2 σ g

lemma ct_link {K : Complex V} {S : Finset V} (hS : S ∈ K.faces) {w : V} (h : insert w S ∈ K.faces)
    {m : ℕ} {x : E R V} (hx : x ∈ SC R (lk K S) (m+1)) : ct R w x ∈ SC R (lk K (insert w S)) m := by
  refine sc_into (f := ct R w) (fun t ht hk => ?_) x hx
  by_cases g : w ∈ t
  · rw [ct_in g]
    obtain ⟨p,q⟩ := (lk_iff hS t).mp ht
    refine Submodule.smul_mem _ _ (basis_sc ((lk_iff h _).mpr ⟨?_,?_⟩) ?_)
    · exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase w t,
        Finset.disjoint_of_subset_right (Finset.erase_subset w t) p⟩
    · convert q using 1
      ext v; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase]
      by_cases e : v = w
      · simp [e,g]
      · simp [e]
    · rw [Finset.card_erase_of_mem g,hk]; rfl
  · rw [ct_out g]; exact Submodule.zero_mem _
lemma ct_none {K : Complex V} {S : Finset V} (hS : S ∈ K.faces) {w : V}
    (h : ¬ (w ∉ S ∧ insert w S ∈ K.faces)) {m : ℕ} {x : E R V} (hx : x ∈ SC R (lk K S) m) :
    ct R w x = 0 := sc_eq (f := ct R w) (g := 0) (fun t ht _ => by
  by_cases g : w ∈ t
  · obtain ⟨p,q⟩ := (lk_iff hS t).mp ht
    exact absurd ⟨fun g' => Finset.disjoint_left.mp p g' g,K.down q (Finset.insert_subset
      (Finset.mem_union_right _ g) Finset.subset_union_left)⟩ h
  · exact ct_out g) x hx

lemma G_in {K : Complex V} (m : ℕ) {S : Finset V} (hS : S ∈ K.faces) (ne : S.Nonempty)
    {x : E R V} (hx : x ∈ SC R (lk K S) m) : G m S x ∈ SC R (cov K S) (m+1) := by
  induction m generalizing S x with
  | zero =>
    rw [G_zero,← basis_one]
    refine Submodule.smul_mem _ _ (basis_sc ?_ (Finset.card_singleton _))
    have := cov_insert hS ne (cov K S).empty
    rwa [insert_empty_eq] at this
  | succ m ih =>
    rw [G_succ]
    refine join_mem R (K := cov K S) (L := cov K S) (mk S) (fun c hc _ => cov_insert hS ne hc)
      (Submodule.sum_mem _ fun w _ => ?_)
    by_cases h : w ∉ S ∧ insert w S ∈ K.faces
    · refine Arche.Lessons.Simplicial.Boundary.monoC ?_
        (ih h.2 (Finset.insert_nonempty _ _) (ct_link hS h.2 hx))
      exact fun c hc => ⟨hc.1,fun σ hσ => Finset.Subset.trans (Finset.subset_insert w S) (hc.2 σ hσ)⟩
    · rw [ct_none hS h hx,map_zero]; exact Submodule.zero_mem _

lemma ct_miss {W : Type} [Fintype W] [LinearOrder W] {K : Complex W} {v : W}
    (h : ∀ t ∈ K.faces, v ∉ t) {k : ℕ} {x : E R W} (hx : x ∈ SC R K k) : ct R v x = 0 :=
  sc_eq (f := ct R v) (g := 0) (fun t ht _ => ct_out (h t ht)) x hx

/-- The coefficient of a sequence in a dual piece. -/
lemma G_coef {K : Complex V} (l : List V) {S : Finset V} (hS : S ∈ K.faces) (ne : S.Nonempty)
    (hl : l.Nodup) (hd : ∀ v ∈ l, v ∉ S) (hK : S ∪ l.toFinset ∈ K.faces) {x : E R V}
    (hx : x ∈ SC R (lk K S) l.length) :
    aug R (Fl V) (cs (G l.length S x) (word R (flag S l))) = aug R V (cs x (word R l)) := by
  induction l generalizing S x with
  | nil =>
    change aug R (Fl V) (cs (G 0 S x) (vtx R (mk S) * 1)) = _
    have := ct_vtx (R := R) (mk S) (mk S) 1
    rw [ct_one,mul_zero,sub_zero,mul_one,ite_eq_left rfl,one_smul] at this
    rw [mul_one,cs_vtx,G_zero,map_smul,this,word,cs_one,map_smul,aug_one]; simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have ha := hd a (.head _)
    have hS' : insert a S ∈ K.faces := K.down hK (Finset.insert_subset (by simp)
      Finset.subset_union_left)
    have hK' : insert a S ∪ l.toFinset ∈ K.faces := by convert hK using 1; ext; simp
    have hd' : ∀ v ∈ l, v ∉ insert a S := fun v hv g => by
      rcases Finset.mem_insert.mp g with rfl|g
      · exact hl.1 hv
      · exact hd v (.tail _ hv) g
    have Y (w : V) (hw : w ∉ S ∧ insert w S ∈ K.faces) :
        G l.length (insert w S) (ct R w x) ∈ SC R (cov K (insert w S)) (l.length+1) :=
      G_in _ hw.2 (Finset.insert_nonempty _ _) (ct_link hS hw.2 hx)
    have miss (w : V) : ct R (mk S) (G l.length (insert w S) (ct R w x)) = 0 := by
      by_cases hw : w ∉ S ∧ insert w S ∈ K.faces
      · exact ct_miss (K := cov K (insert w S)) (fun t ht g => hw.1 (ht.2 _ g (Finset.mem_insert_self _ _))) (Y w hw)
      · rw [ct_none hS hw hx,map_zero,map_zero]
    have start (T : Finset V) : ∃ y, word R (flag T l) = vtx R (mk T) * y := by
      cases l <;> exact ⟨_,rfl⟩
    rw [flag,word,cs_mul,cs_vtx,List.length_cons,G_succ,ct_vtx,ite_eq_left rfl,one_smul,map_sum,
      Finset.sum_eq_zero (fun w _ => miss w),mul_zero,sub_zero]
    obtain ⟨f,hf⟩ := cs_lin (R := R) (word R (flag (insert a S) l))
    rw [hf,map_sum,Finset.sum_eq_single a,← hf,
      ih hS' (Finset.insert_nonempty _ _) hl.2 hd' hK' (ct_link hS hS' hx),
      word,cs_mul,cs_vtx]
    · intro w _ hw
      rw [← hf]
      obtain ⟨y,e⟩ := start (insert a S)
      rw [e,cs_mul,cs_vtx]
      have : ct R (mk (insert a S)) (G l.length (insert w S) (ct R w x)) = 0 := by
        by_cases h : w ∉ S ∧ insert w S ∈ K.faces
        · exact ct_miss (K := cov K (insert w S)) (fun t ht g => ((Finset.mem_insert.mp (ht.2 _ g
            (Finset.mem_insert_self _ _))).elim hw h.1)) (Y w h)
        · rw [ct_none hS h hx,map_zero,map_zero]
      rw [this]
      obtain ⟨f,hf⟩ := cs_lin (R := R) y
      rw [hf,map_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- The coefficient of a simplex of the largest dimension. -/
lemma top_coef {K : Complex V} {n : ℕ} {c : E R V} (hc : c ∈ SC R K n) {t : Finset V}
    (ht : t.card = n) : aug R V (cs c (basis R t)) = (basis R).repr c t := by
  obtain ⟨f,hf⟩ := cs_lin (R := R) (basis R t)
  rw [hf]
  refine sc_eq (f := aug R V ∘ₗ f) (g := (basis R).coord t) (fun u _ hu => ?_) c hc
  change aug R V (f (basis R u)) = (basis R).repr (basis R u) t
  rw [← hf]
  by_cases h : u = t
  · subst h
    rw [canonical,cs_self (ordered_nodup u),aug_one,← canonical]; simp
  · have : ¬ (ordered t).toFinset ⊆ u := by
      rw [ordered_set]
      exact fun g => h (Finset.eq_of_subset_of_card_le g (by omega)).symm
    rw [canonical R t,cs_sub _ _ this,map_zero]
    simp [Ne.symm h]

/-! ### The complexes -/
variable (R V) in
/-- The chains of `K'` without the augmentation. -/
def Am : Cx.{0} R := ⟨fun _ => E R (Fl V),fun | 0 => 0 | _+1 => d R,
  fun | 0,_ => rfl | _+1,x => ddE x⟩
variable (R V) in
/-- The cochains with the coboundary `(-1)^(p+1) δ` on the degree `p`. The index `j` stands for the
degree `p = n + 1 - j`. -/
def Co : Cx.{0} R := ⟨fun _ => E R V →ₗ[R] R,fun _ => LinearMap.lcomp R R (dt R V),fun _ a =>
  LinearMap.ext fun x => (congrArg a (dt_dt x)).trans (map_zero a)⟩

/-- `Θ`, with the target of index `m + 1`. -/
def theta (n : ℕ) (c : E R V) (m : ℕ) : (E R V →ₗ[R] R) →ₗ[R] E R (Fl V) :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset V => s.card + m = n+1),
    (LinearMap.applyₗ (basis R s)).smulRight (G m s (cs c (basis R s)))
lemma theta_apply (n : ℕ) (c : E R V) (m : ℕ) (a : E R V →ₗ[R] R) : theta n c m a =
    ∑ s ∈ Finset.univ.filter (fun s : Finset V => s.card + m = n+1),
      a (basis R s) • G m s (cs c (basis R s)) := by
  simp [theta,LinearMap.sum_apply]

/-- `∂Θ(a) = (-1)^(p+1) Θ(δa)`. -/
theorem theta_bd (n : ℕ) {c : E R V} (hc : d R c = 0) (m : ℕ) (a : E R V →ₗ[R] R) :
    d R (theta n c (m+1) a) = theta n c m (a ∘ₗ dt R V) := by
  have L (s : Finset V) : d R (G (m+1) s (cs c (basis R s))) =
      ∑ w ∈ sᶜ, kap R (insert w s) w • G m (insert w s) (cs c (basis R (insert w s))) := by
    rw [G_bd m s _ (by rw [canonical]; exact cs_cycle hc _),
      ← Finset.sum_subset (Finset.subset_univ sᶜ) (fun w _ h => ?_)]
    · refine Finset.sum_congr rfl fun w hw => ?_
      have := (kap_spec (R := R) (Finset.mem_insert_self w s)).2
      rw [Finset.erase_insert (Finset.mem_compl.mp hw)] at this
      rw [← cs_vtx,← cs_mul,this,map_smul,map_smul]
    · rw [← cs_vtx,← cs_mul,← basis_one,basis_mul_zero (by
        rw [Finset.disjoint_singleton_right]
        exact fun g => h (Finset.mem_compl.mpr g)),map_zero,map_zero]
  rw [theta_apply,theta_apply,map_sum]
  simp only [map_smul,L,LinearMap.comp_apply,dt_sum,map_sum,Finset.smul_sum,Finset.sum_smul,
    smul_smul,smul_eq_mul]
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨insert p.2 p.1,p.2⟩) (fun p => ⟨p.1.erase p.2,p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s,w⟩ h
    simp only [Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl] at h ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem h.2]; omega,Finset.mem_insert_self _ _⟩
  · rintro ⟨s,w⟩ h
    simp only [Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl] at h ⊢
    have := Finset.card_pos.mpr ⟨w,h.2⟩
    exact ⟨by rw [Finset.card_erase_of_mem h.2]; omega,Finset.notMem_erase _ _⟩
  · rintro ⟨s,w⟩ h
    simp only [Finset.mem_sigma,Finset.mem_compl] at h
    simp [Finset.erase_insert h.2]
  · rintro ⟨s,w⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨s,w⟩ h
    simp only [Finset.mem_sigma,Finset.mem_compl] at h
    simp only [Finset.erase_insert h.2]
    rw [mul_comm]

/-- `Θ` as a map of complexes. -/
def Tht (n : ℕ) {c : E R V} (hc : d R c = 0) : Hom (Co R V) (Am R V) where
  f := fun | 0 => 0 | m+1 => theta n c m
  comm := fun | 0,x => by rfl
              | m+1,x => theta_bd n hc m x
end Arche.Lessons.Singular.Dual
