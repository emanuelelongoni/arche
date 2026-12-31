import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.ThreeChains
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Balance
open Polynomial
noncomputable section
/-- After changing charts the leading coefficient is b'^(2v) g(1/b'). -/
def other (v : ℕ) (g : ℂ[X]) := g.reverse * X^(2*v-g.natDegree)

lemma transition (v : ℕ) (g : ℂ[X]) (deg : g.natDegree ≤ 2*v) (x : ℂ) (hx : x ≠ 0) :
    (other v g).eval x = x^(2*v) * g.eval x⁻¹ := by
  let := invertibleOfNonzero (inv_ne_zero hx)
  have e := eval₂_reverse_mul_pow (RingHom.id ℂ) x⁻¹ g
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, inv_pow, ← div_eq_mul_inv] at e
  rw [other, eval_mul, eval_pow, eval_X, (div_eq_iff (pow_ne_zero _ hx)).mp e,
    mul_assoc, ← pow_add, Nat.add_sub_of_le deg, mul_comm]

lemma finiteRoots (g : ℂ[X]) :
    (∑ z ∈ g.roots.toFinset, rootMultiplicity z g) = g.natDegree := by
  simp_rw [← count_roots]
  exact (Multiset.toFinset_sum_count_eq _).trans (IsAlgClosed.splits g).natDegree_eq_card_roots.symm

/-- At the two chart origins remove the order of the adjacent line, zero if absent.
All other finite contacts are unchanged. -/
def contacts (v l r : ℕ) (g : ℂ[X]) :=
  (∑ z ∈ insert 0 g.roots.toFinset, (rootMultiplicity z g - if z = 0 then l else 0)) +
    (rootMultiplicity 0 (other v g) - r)

lemma chain (v l r : ℕ) (g : ℂ[X]) (hg : g ≠ 0) (deg : g.natDegree ≤ 2*v)
    (hl : l ≤ rootMultiplicity 0 g) (hr : r ≤ rootMultiplicity 0 (other v g)) :
    2*v = l + r + contacts v l r g ∧ l+r ≤ 2*v ∧
    (2*v = l+r ↔ contacts v l r g = 0) := by
  have inf : rootMultiplicity 0 (other v g) = 2*v - g.natDegree := by
    rw [other, rootMultiplicity_eq_natTrailingDegree',
      natTrailingDegree_mul_X_pow (mt reverse_eq_zero.mp hg), natTrailingDegree_reverse, zero_add]
  have zeros : (∑ z ∈ insert 0 g.roots.toFinset, rootMultiplicity z g) = g.natDegree := by
    by_cases h : 0 ∈ g.roots.toFinset
    · simpa [Finset.insert_eq_of_mem h] using finiteRoots g
    rw [Finset.sum_insert h, finiteRoots, ← count_roots, Multiset.count_eq_zero.mpr
      (by simpa using h), zero_add]
  have eq : 2*v = l+r+contacts v l r g := by
    unfold contacts
    rw [Finset.sum_tsub_distrib, zeros, Finset.sum_ite_eq', ite_eq_left (Finset.mem_insert_self _ _)]
    · have le : l ≤ g.natDegree := hl.trans (by rw [rootMultiplicity_eq_natTrailingDegree']; exact g.natTrailingDegree_le_natDegree)
      omega
    · intro z _
      split
      · subst z; exact hl
      · exact Nat.zero_le _
  exact ⟨eq, by omega, by omega⟩

lemma middle {k : ℕ} (N v c : ℕ) (n e adj contact : Fin k → ℕ)
    (hN : 0 < N) (hn : ∀ i, 2 ≤ n i)
    (pole : (∑ i, (1 - 1 / (n i : ℝ))) = 2 - 2 / N)
    (degree : 2*(v : ℝ) = (∑ i, (e i : ℝ)*N/n i) + c*N)
    (localOrder : ∀ i, (adj i : ℝ) + contact i = (((n i : ℝ)-1)*v + e i)/n i) :
    2*v = (∑ i, adj i) + (c + ∑ i, contact i) ∧ (∑ i, adj i) ≤ 2*v ∧
    (2*v = (∑ i, adj i) ↔ c = 0 ∧ ∀ i, contact i = 0) := by
  have eq (i : Fin k) : (adj i : ℝ) + contact i =
      (1-1/(n i : ℝ))*v + (e i*N/(n i : ℝ))/N := by
    have := hn i
    rw [localOrder]
    field_simp
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, pole,
    ← Finset.sum_div, eq_sub_of_add_eq degree.symm] at total
  have h : 2*v = (∑ i, adj i) + (c + ∑ i, contact i) := by
    have nz : (N : ℝ) ≠ 0 := by positivity
    field_simp at total
    exact_mod_cast (show 2*(v : ℝ) = (∑ i, (adj i : ℝ)) + (c + ∑ i, (contact i : ℝ)) by
      apply mul_left_cancel₀ nz; linarith)
  refine ⟨h,by omega,?_⟩
  rw [h, Nat.add_eq_left, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)]
  simp

open ThreeChains

/-- The nonzero terms of an invariant in the cyclic coordinates s,t. On an arm
s is the squared coordinate, so u is half the total degree before the blow-up. -/
structure Data (n : ℕ) where
  size : ℕ
  pos : 0 < size
  c : Fin size → ℂ
  u : Fin size → ℕ
  b : Fin size → ℕ
  nz : ∀ i, c i ≠ 0
  inj : Function.Injective fun i => (u i, b i)
  cong : ∀ i, u i ≡ b i [MOD n]

namespace Data
variable {n : ℕ} (D : Data n)

def w (m : ℕ) (i : Fin D.size) := weight n m (D.u i) (D.b i)

def val (m : ℕ) := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0,D.pos⟩⟩) (D.w m)

lemma lower (m : ℕ) (i : Fin D.size) : D.val m ≤ D.w m i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- The terms remaining after removing the transverse power and restricting
to the line indexed by m. -/
def face (m : ℕ) := Finset.univ.filter fun i => D.w m i = D.val m

lemma mem {m : ℕ} {i : Fin D.size} : i ∈ D.face m ↔ D.w m i = D.val m := by simp [face]

lemma exists_face (m : ℕ) : (D.face m).Nonempty := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0,D.pos⟩⟩) (D.w m)
  exact ⟨i,(D.mem).mpr e.symm⟩

def lead (m : ℕ) (a : Fin D.size → ℕ) := ∑ i ∈ D.face m, C (D.c i) * X ^ a i

lemma lead_min {m : ℕ} {a : Fin D.size → ℕ}
    (inj : Set.InjOn a (D.face m)) {j : Fin D.size} (hj : j ∈ D.face m)
    (least : ∀ i ∈ D.face m, a j ≤ a i) :
    D.lead m a ≠ 0 ∧ rootMultiplicity 0 (D.lead m a) = a j := by
  have hc : (D.lead m a).coeff (a j) ≠ 0 := by
    unfold lead
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem j hj]
    · simpa [coeff_C_mul_X_pow] using D.nz j
    intro i hi ne
    exact (coeff_C_mul_X_pow _ _ _).trans (ite_eq_right (fun e => ne (inj hi hj e.symm)))
  have hp : D.lead m a ≠ 0 := fun e => hc (by rw [e,coeff_zero])
  refine ⟨hp,?_⟩
  rw [rootMultiplicity_eq_natTrailingDegree']
  apply le_antisymm (natTrailingDegree_le_of_ne_zero hc)
  by_contra! h
  apply coeff_natTrailingDegree_eq_zero.not.mpr hp
  rw [lead,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  exact (coeff_C_mul_X_pow _ _ _).trans (ite_eq_right (h.trans_le (least i hi)).ne)

lemma reflection {k : ℕ} (hk : k+2 ≤ n) (i : Fin D.size) :
    D.w k i + D.w (k+2) i = 2*D.w (k+1) i := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
  unfold w
  rw [mul_add,mul_left_comm n 2,scaled (by omega : k ≤ n) (D.cong i),
    scaled hk (D.cong i),scaled (by omega : k+1 ≤ n) (D.cong i)]
  rw [show n-k = n-(k+2)+2 by omega,show n-(k+1) = n-(k+2)+1 by omega]
  ring

lemma distinct {k : ℕ} (hk : k < n) :
    Function.Injective (fun i => (D.w k i,D.w (k+1) i)) :=
  chain_inj hk D.inj D.cong

lemma chain_data {k : ℕ} (hk : k+2 ≤ n) :
    let v := D.val (k+1)
    let g := D.lead (k+1) (D.w k)
    let h := D.lead (k+1) (D.w (k+2))
    g ≠ 0 ∧ g.natDegree ≤ 2*v ∧ D.val k ≤ rootMultiplicity 0 g ∧
    D.val (k+2) ≤ rootMultiplicity 0 h ∧ h = other v g := by
  intro v g h
  have left : Set.InjOn (D.w k) (D.face (k+1)) := by
    intro i hi j hj e
    exact D.distinct (by omega : k < n) (Prod.ext e ((D.mem.mp hi).trans (D.mem.mp hj).symm))
  have right : Set.InjOn (D.w (k+2)) (D.face (k+1)) := by
    intro i hi j hj e
    exact D.distinct (by omega : k+1 < n) (Prod.ext ((D.mem.mp hi).trans (D.mem.mp hj).symm) e)
  obtain ⟨i,hi,li⟩ := Finset.exists_min_image _ (D.w k) (D.exists_face (k+1))
  obtain ⟨j,hj,lj⟩ := Finset.exists_min_image _ (D.w (k+2)) (D.exists_face (k+1))
  obtain ⟨nz,le⟩ := D.lead_min left hi li
  have re := (D.lead_min right hj lj).2
  have sum (t) (ht : t ∈ D.face (k+1)) : D.w k t + D.w (k+2) t = 2*v :=
    (D.reflection hk t).trans (congrArg (2 * ·) (D.mem.mp ht))
  have deg : g.natDegree ≤ 2*v := by
    apply natDegree_sum_le_of_forall_le
    intro t ht
    rw [natDegree_C_mul (D.nz t),natDegree_X_pow]
    exact (Nat.le_add_right _ _).trans_eq (sum t ht)
  refine ⟨nz,deg,(D.lower _ i).trans_eq le.symm,(D.lower _ j).trans_eq re.symm,?_⟩
  apply sub_eq_zero.mp
  apply eq_zero_of_infinite_isRoot
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono ?_
  intro x hx
  have nx : x ≠ 0 := hx.2
  change (h - other v g).eval x = 0
  rw [eval_sub,sub_eq_zero,transition _ _ deg x nx]
  unfold h g lead
  rw [eval_finsetSum,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← sum t ht,pow_add]
  simp only [eval_mul,eval_C,eval_pow,eval_X,inv_pow]
  field_simp

def mult := rootMultiplicity 0 (D.lead n D.b)
def zeroOrder := rootMultiplicity 0 (D.lead n (D.w (n-1)))
def contact := D.zeroOrder - D.val (n-1)

lemma at_end (hn : 2 ≤ n) (i : Fin D.size) : D.w n i = D.u i := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
  simpa [w] using (scaled (le_refl n) (D.cong i))

lemma pole_data (hn : 2 ≤ n) :
    D.val (n-1) ≤ D.zeroOrder ∧
    (D.val (n-1) : ℝ) + D.contact = (((n : ℝ)-1)*D.val n+D.mult)/n := by
  have eq {i} (hi : i ∈ D.face n) : D.u i = D.val n :=
    (D.at_end hn i).symm.trans (D.mem.mp hi)
  have scale {i} (hi : i ∈ D.face n) :
      n * D.w (n-1) i = (n-1)*D.val n + D.b i := by
    unfold w
    rw [scaled (by omega : n-1 ≤ n) (D.cong i),eq hi,show n-(n-1) = 1 by omega,one_mul]
  have first : Set.InjOn D.b (D.face n) :=
    fun i hi j hj e => D.inj (Prod.ext ((eq hi).trans (eq hj).symm) e)
  have next : Set.InjOn (D.w (n-1)) (D.face n) := by
    intro i hi j hj e
    have := scale hi
    rw [e,scale hj] at this
    exact first hi hj (Nat.add_left_cancel this.symm)
  obtain ⟨i,hi,li⟩ := Finset.exists_min_image _ D.b (D.exists_face n)
  have mi : D.mult = D.b i := (D.lead_min first hi li).2
  have zi : D.zeroOrder = D.w (n-1) i := by
    refine (D.lead_min next hi ?_).2
    intro j hj
    apply le_of_mul_le_mul_left _ (show 0 < n by omega)
    rw [scale hi,scale hj]
    exact Nat.add_le_add_left (li j hj) _
  have bound := (D.lower _ i).trans_eq zi.symm
  refine ⟨bound,?_⟩
  rw [← Nat.cast_add,contact,Nat.add_sub_of_le bound,zi,mi,eq_div_iff (by positivity : (n : ℝ) ≠ 0),
    mul_comm,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ n) (R := ℝ)]
  exact_mod_cast scale hi

end Data

/-- The projective multiplicity of the form x^(2v) f(y/x). -/
def multiplicity (v : ℕ) (f : ℂ[X]) : Option ℂ → ℕ
  | none => rootMultiplicity 0 (other v f)
  | some z => rootMultiplicity z f

lemma count (v : ℕ) (f : ℂ[X]) (hf : f ≠ 0) (deg : f.natDegree ≤ 2*v)
    (S : Finset (Option ℂ)) (cover : ∀ p, multiplicity v f p ≠ 0 → p ∈ S) :
    (∑ p ∈ S, multiplicity v f p) = 2*v := by
  let T := insert none (f.roots.toFinset.image some)
  have he : (∑ p ∈ S, multiplicity v f p) = ∑ p ∈ T, multiplicity v f p := by
    trans ∑ p ∈ S ∪ T, multiplicity v f p
    · exact Finset.sum_subset Finset.subset_union_left (fun p _ h => not_ne_iff.mp (mt (cover p) h))
    symm
    apply Finset.sum_subset Finset.subset_union_right
    rintro (_|z) _ h
    · simp [T] at h
    simp [T] at h
    change rootMultiplicity z f = 0
    exact rootMultiplicity_eq_zero (h hf)
  unfold T at he
  rw [he,Finset.sum_insert (by simp),Finset.sum_image
    (Function.Injective.injOn (Option.some_injective ℂ))]
  change rootMultiplicity 0 (other v f) + (∑ z ∈ f.roots.toFinset, rootMultiplicity z f) = _
  rw [finiteRoots,other,rootMultiplicity_eq_natTrailingDegree',
    natTrailingDegree_mul_X_pow (mt reverse_eq_zero.mp hf),natTrailingDegree_reverse]
  omega

variable {k t N v : ℕ} {n : Fin k → ℕ}

/-- A finite family of orbits covering all zeros, including every pole orbit.
At a pole the multiplicity is read in its chosen coordinates from the lowest
form. The other orbits have trivial stabilizer. -/
structure Orbits (N v : ℕ) (n : Fin k → ℕ) (D : ∀ i, Data (n i)) (c : Fin t → ℕ) where
  f : ℂ[X]
  nonzero : f ≠ 0
  homogeneous : f.natDegree ≤ 2*v
  O : Fin k ⊕ Fin t → Finset (Option ℂ)
  separate : Set.PairwiseDisjoint (Set.univ : Set (Fin k ⊕ Fin t)) O
  cover : ∀ p, multiplicity v f p ≠ 0 → ∃ j, p ∈ O j
  poles : ∀ i, (O (.inl i)).card * n i = N
  free : ∀ j, (O (.inr j)).card = N
  inChart : ∀ i p, p ∈ O (.inl i) → multiplicity v f p = (D i).mult
  ordinary : ∀ j p, p ∈ O (.inr j) → multiplicity v f p = c j

lemma orbit_degree {D : ∀ i, Data (n i)} {c : Fin t → ℕ}
    (A : Orbits N v n D c) (hn : ∀ i, 2 ≤ n i) :
    2*(v : ℝ) = (∑ i, ((D i).mult : ℝ)*N/n i) + (↑(∑ j, c j) : ℝ)*N := by
  have he := count v A.f A.nonzero A.homogeneous (Finset.univ.biUnion A.O)
    (fun p h => by obtain ⟨j,hj⟩ := A.cover p h; exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩)
  rw [Finset.sum_biUnion (by simpa using A.separate),Fintype.sum_sum_type] at he
  have pol (i) : (∑ p ∈ A.O (.inl i), multiplicity v A.f p) =
      (D i).mult * (A.O (.inl i)).card := by
    rw [Finset.sum_congr rfl (A.inChart i),Finset.sum_const,smul_eq_mul,mul_comm]
  have ord (j) : (∑ p ∈ A.O (.inr j), multiplicity v A.f p) = c j * N := by
    rw [Finset.sum_congr rfl (A.ordinary j),Finset.sum_const,A.free,smul_eq_mul,mul_comm]
  simp_rw [pol,ord] at he
  rw [← Finset.sum_mul] at he
  have e (i) : ((D i).mult : ℝ)*N/n i = (D i).mult * (A.O (.inl i)).card := by
    have := hn i
    rw [div_eq_iff (by positivity : (n i : ℝ) ≠ 0),mul_assoc]
    exact_mod_cast congrArg ((D i).mult * ·) (A.poles i).symm
  simp_rw [e]
  exact_mod_cast he.symm

/-- Divide a two-variable chart expansion by the power of the transverse
coordinate, then restrict to the exceptional axis. -/
lemma restriction {m : ℕ} (D : Data m) (j : ℕ) (a : Fin D.size → ℕ) :
    (∀ x y : ℂ, expansion D.c (D.w j) a (x,y) =
      x^D.val j * expansion D.c (fun i => D.w j i - D.val j) a (x,y)) ∧
    (∀ y : ℂ, expansion D.c (fun i => D.w j i - D.val j) a (0,y) =
      (D.lead j a).eval y) := by
  refine ⟨fun x y => factor _ _ _ _ (D.lower j) _,?_⟩
  intro y
  rw [Data.lead,eval_finsetSum,Data.face,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : D.w j i = D.val j
  · simp [e]
  · have ne : D.w j i - D.val j ≠ 0 := by have := D.lower j i; omega
    simp [e,zero_pow ne]

/-- At each end of the chain the axis may be absent from the exceptional
divisor, in which case we subtract zero. -/
theorem certificate :
    (∀ {m : ℕ} (D : Data m) (j : ℕ) (a : Fin D.size → ℕ),
      (∀ x y : ℂ, expansion D.c (D.w j) a (x,y) =
        x^D.val j * expansion D.c (fun i => D.w j i - D.val j) a (x,y)) ∧
      (∀ y : ℂ, expansion D.c (fun i => D.w j i - D.val j) a (0,y) =
        (D.lead j a).eval y)) ∧
    (∀ {m : ℕ} (D : Data m) (j l r : ℕ), j+2 ≤ m →
      (l = 0 ∨ l = D.val j) → (r = 0 ∨ r = D.val (j+2)) →
      let u := D.val (j+1)
      let g := D.lead (j+1) (D.w j)
      let h := D.lead (j+1) (D.w (j+2))
      g ≠ 0 ∧ g.natDegree ≤ 2*u ∧ l ≤ rootMultiplicity 0 g ∧ r ≤ rootMultiplicity 0 h ∧
      h = other u g ∧ (∀ x ≠ (0 : ℂ), h.eval x = x^(2*u) * g.eval x⁻¹) ∧
      2*u = l+r+contacts u l r g ∧ l+r ≤ 2*u ∧
      (2*u = l+r ↔ contacts u l r g = 0)) ∧
    (∀ {k t N v : ℕ} {n : Fin k → ℕ} (D : ∀ i, Data (n i)) (c : Fin t → ℕ),
      Orbits N v n D c → 0 < N → (∀ i, 2 ≤ n i) →
      (∀ i, (D i).val (n i) = v) →
      (∑ i, (1 - 1 / (n i : ℝ))) = 2 - 2 / N →
      let adj := fun i => (D i).val (n i-1)
      (∀ i, adj i ≤ (D i).zeroOrder ∧
        (adj i : ℝ) + (D i).contact = (((n i : ℝ)-1)*v+(D i).mult)/n i) ∧
      2*v = (∑ i, adj i) + ((∑ j, c j) + ∑ i, (D i).contact) ∧ (∑ i, adj i) ≤ 2*v ∧
      (2*v = (∑ i, adj i) ↔ (∀ j, c j = 0) ∧ ∀ i, (D i).contact = 0)) := by
  refine ⟨fun D j a => restriction D j a,?_,?_⟩
  · intro m D j l r hj hl hr u g h
    obtain ⟨nz,deg,L,R,tr⟩ := D.chain_data hj
    have le : l ≤ rootMultiplicity 0 g := (hl.elim (fun e => e ▸ Nat.zero_le _) Eq.le).trans L
    have re : r ≤ rootMultiplicity 0 h := (hr.elim (fun e => e ▸ Nat.zero_le _) Eq.le).trans R
    refine ⟨nz,deg,le,re,tr,?_,chain u l r g nz deg le (tr ▸ re)⟩
    exact fun x hx => (congrArg (eval x) tr).trans (transition u g deg x hx)
  intro k t N v n D c A hN hn hv pole adj
  have data (i) := (D i).pole_data (hn i)
  simp_rw [hv] at data
  refine ⟨data,?_⟩
  have result := Balance.middle N v (∑ j, c j) n (fun i => (D i).mult) adj
    (fun i => (D i).contact) hN hn pole (orbit_degree A hn) (fun i => (data i).2)
  simpa only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Finset.mem_univ,forall_const] using result

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Balance
