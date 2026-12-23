import Mathlib
import Arche.Lessons.Ramsey.Hypergraph

namespace Arche.Lessons.Ramsey.HappyEnding
open Finset
open scoped Classical
abbrev Plane := Fin 2 → ℝ
variable {S T : Finset Plane} {x y : Plane}

-- A line through two points is a level set of a linear functional.
def General (S : Finset Plane) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ f : Plane →ₗ[ℝ] ℝ, f x = f y ∧
    ∀ z ∈ S, z ≠ x → z ≠ y → f z ≠ f x

def Position (S : Finset Plane) :=
  ∀ x ∈ S, x ∉ convexHull ℝ ((S : Set Plane) \ {x})

lemma General.sub (g : General S) (h : T ⊆ S) : General T := by
  intro a ha b hb ne
  obtain ⟨f,e,p⟩ := g a (h ha) b (h hb) ne
  exact ⟨f,e,fun z hz => p z (h hz)⟩

lemma Position.sub (g : Position S) (h : T ⊆ S) : Position T :=
  fun a ha H => g a (h ha) (convexHull_mono (show (T : Set Plane) \ {a} ⊆ (S : Set Plane) \ {a} from fun _ hz => ⟨h hz.1,hz.2⟩) H)

lemma outside (g : General S) (hx : x ∈ S) (sub : T ⊆ S) (miss : x ∉ T)
    (n : T.card ≤ 2) : x ∉ convexHull ℝ (T : Set Plane) := by
  interval_cases h : T.card
  · rw [card_eq_zero.mp h]
    simp
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h
    simpa using miss
  · obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp h
    obtain ⟨f,e,p⟩ := g a (sub (by simp)) b (sub (by simp)) ne
    simp only [mem_insert,mem_singleton,not_or] at miss
    rw [coe_insert,coe_singleton,convexHull_pair]
    rintro ⟨u,v,_,_,uv,rfl⟩
    apply p _ hx miss.1 miss.2
    rw [map_add,map_smul,map_smul,← e,← add_smul,uv,one_smul]

lemma small (g : General S) (n : S.card ≤ 3) : Position S := by
  intro a ha
  rw [← coe_erase]
  apply outside g ha (erase_subset _ _) (notMem_erase _ _)
  rw [card_erase_of_mem ha]
  omega

-- On the boundary line only the apex remains.
lemma apex {a b d e : Plane} (ne : d ≠ e) (f : Plane →ₗ[ℝ] ℝ)
    (eq : f d = f e) (ha : f d < f a) (hb : f d < f b) :
    d ∉ convexHull ℝ ({e,a,b} : Set Plane) := by
  rw [convexHull_insert (by simp : ({a,b} : Set Plane).Nonempty),convexJoin_singleton_left]
  intro hd
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hd
  obtain ⟨mem,u,v,hu,hv,uv,ed⟩ := Set.mem_iUnion.mp hz
  have gt : f d < f z := convexHull_min (show ({a,b} : Set Plane) ⊆ {w | f d < f w} by rintro w (rfl | rfl) <;> assumption)
    (convex_halfSpace_gt f.isLinear (f d)) mem
  have h := congrArg f ed
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← eq] at h
  have zero : v = 0 := by
    by_contra hn
    linarith [congrArg (fun r => r * f d) uv, mul_pos (lt_of_le_of_ne hv (Ne.symm hn)) (sub_pos.mpr gt)]
  have one : u = 1 := by linarith
  apply ne
  simpa [one,zero] using ed.symm

lemma sameSide (g : General S) (K : Finset Plane) (sub : K ⊆ S) (n : 3 ≤ K.card)
    (hd : x ∈ S) (he : y ∈ S) (ne : x ≠ y) (dx : x ∉ K) (ey : y ∉ K) :
    ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ ∃ f : Plane →ₗ[ℝ] ℝ,
      f x = f y ∧ f x < f a ∧ f x < f b := by
  obtain ⟨f,e,p⟩ := g _ hd _ he ne
  have off (a) (ha : a ∈ K) := p a (sub ha) (by aesop) (by aesop)
  obtain ⟨a,ha,b,hb,ab,h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := K) (t := (univ : Finset Bool)) (f := fun z => decide (f x < f z))
    (by simp; omega) (fun _ _ => mem_univ _)
  refine ⟨a,ha,b,hb,ab,?_⟩
  simp only [decide_eq_decide] at h
  by_cases lt : f x < f a
  · exact ⟨f,e,lt,h.mp lt⟩
  exact ⟨-f,by simp [e],by simpa using lt_of_le_of_ne (le_of_not_gt lt) (off a ha),
    by simpa using lt_of_le_of_ne (le_of_not_gt (mt h.mpr lt)) (off b hb)⟩

/-- comb.ramsey.happy-ending.proof (a). Choose corners or cut the triangle. -/
theorem five (g : General S) (n : S.card = 5) : ∃ T ⊆ S, T.card = 4 ∧ Position T := by
  let H := convexHull ℝ (S : Set Plane)
  have ext : H.extremePoints ℝ ⊆ (S : Set Plane) := extremePoints_convexHull_subset
  have fin := S.finite_toSet.subset ext
  let K := fin.toFinset
  have co : (K : Set Plane) = H.extremePoints ℝ := fin.coe_toFinset
  have sub : K ⊆ S := by
    intro x hx
    exact ext (by rw [← co]; exact hx)
  have corner (a) (ha : a ∈ K) : a ∉ convexHull ℝ ((S : Set Plane) \ {a}) := by
    have mem : a ∈ H.extremePoints ℝ := by rw [← co]; exact ha
    have cv : Convex ℝ H := convex_convexHull ..
    have bound : (S : Set Plane) \ {a} ⊆ H \ {a} :=
      fun _ h => ⟨subset_convexHull ℝ _ h.1,h.2⟩
    exact fun h => (cv.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp mem).2
      (convexHull_mono bound h)
  by_cases many : 4 ≤ K.card
  · obtain ⟨T,st,ct⟩ := exists_subset_card_eq many
    refine ⟨T,st.trans sub,ct,fun a ha => ?_⟩
    have bound : (T : Set Plane) \ {a} ⊆ (S : Set Plane) \ {a} :=
      fun _ h => ⟨sub (st h.1),h.2⟩
    exact fun h => corner a (st ha) (convexHull_mono bound h)
  have hull : convexHull ℝ (K : Set Plane) = H := by
    rw [co,← (fin.isCompact_convexHull ℝ).isClosed.closure_eq]
    exact closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull ℝ)
      (convex_convexHull ..)
  have size := card_sdiff_of_subset sub
  have three : K.card = 3 := by
    by_contra h
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (S \ K).card by omega)
    obtain ⟨hd,miss⟩ := mem_sdiff.mp hd
    exact outside g hd sub miss (by omega) (by rw [hull]; exact subset_convexHull ℝ _ hd)
  obtain ⟨d,e,de,pair⟩ := card_eq_two.mp (show (S \ K).card = 2 by omega)
  obtain ⟨hd,dk⟩ := mem_sdiff.mp (show d ∈ S \ K by rw [pair]; simp)
  obtain ⟨he,ek⟩ := mem_sdiff.mp (show e ∈ S \ K by rw [pair]; simp)
  obtain ⟨a,ha,b,hb,ab,f,eq,fa,fb⟩ := sameSide g K sub three.ge hd he de dk ek
  have ad : a ≠ d := by aesop
  have ae : a ≠ e := by aesop
  have bd : b ≠ d := by aesop
  have be : b ≠ e := by aesop
  let Q : Finset Plane := {a,b,d,e}
  have qs : Q ⊆ S := by
    intro w hw
    simp only [Q,mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact sub ha
    · exact sub hb
    · exact hd
    · exact he
  refine ⟨Q,qs,by simp [Q,ab,ad,ae,bd,be,de],?_⟩
  intro x hx
  have bound : (Q : Set Plane) \ {x} ⊆ (S : Set Plane) \ {x} :=
    fun _ h => ⟨qs h.1,h.2⟩
  simp only [Q,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact fun h => corner _ ha (convexHull_mono bound h)
  · exact fun h => corner _ hb (convexHull_mono bound h)
  · have cut : (Q : Set Plane) \ {x} ⊆ {e,a,b} := by simp [Q,Set.subset_def]
    exact fun h => apex de f eq fa fb (convexHull_mono cut h)
  · have cut : (Q : Set Plane) \ {x} ⊆ {d,a,b} := by simp [Q,Set.subset_def]
    exact fun h => apex de.symm f eq.symm (eq ▸ fa) (eq ▸ fb) (convexHull_mono cut h)

-- Step 2. Pad a Carathéodory witness to four points.
lemma fourTest (n : 4 ≤ S.card) (h : ∀ T ⊆ S, T.card = 4 → Position T) : Position S := by
  intro x hx bad
  rw [convexHull_eq_union] at bad
  simp only [Set.mem_iUnion] at bad
  obtain ⟨T,sub,ind,mem⟩ := bad
  have bound : T.card ≤ 3 := by
    simpa [Plane] using ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have st : insert x T ⊆ S := insert_subset hx fun _ ht => (sub ht).1
  obtain ⟨W,sw,ws,card⟩ := exists_subsuperset_card_eq st
    ((card_insert_le ..).trans (show T.card + 1 ≤ 4 by omega)) n
  have incl : (T : Set Plane) ⊆ (W : Set Plane) \ {x} :=
    fun z hz => ⟨sw (mem_insert_of_mem hz),(sub hz).2⟩
  exact h W ws card x (sw (mem_insert_self ..)) (convexHull_mono incl mem)

/-- comb.ramsey.happy-ending.proof (b). Colour quadruples and seek n+1 points. -/
theorem happyEnding (n : ℕ) (_hn : 1 ≤ n) :
    ∃ N : ℕ, ∀ S : Finset Plane, S.card = N → General S → ∃ T ⊆ S, T.card = n ∧ Position T := by
  by_cases low : n ≤ 3
  · exact ⟨n,fun S h g => ⟨S,Subset.rfl,h,small g (h.trans_le low)⟩⟩
  obtain ⟨N,H⟩ := Hypergraph.finitePart (C := Bool) (r := 4) (m := n+1)
    (by decide) (by omega)
  refine ⟨N,fun S h g => ?_⟩
  subst N
  let f (i : ℕ) : Plane := if hi : i < S.card then (S.equivFin.symm ⟨i,hi⟩).val else 0
  have inj : Set.InjOn f (↑(range S.card) : Set ℕ) := by
    intro i hi j hj eq
    simp only [mem_coe,mem_range] at hi hj
    simp only [f,dite_eq_left hi,dite_eq_left hj] at eq
    exact congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext eq))
  obtain ⟨Y,ys,cy,c,mono⟩ := H (fun U => decide (Position (U.image f)))
  let M := Y.image f
  have ms : M ⊆ S := by
    apply image_subset_iff.mpr
    intro i hi
    rw [show f i = _ from dite_eq_left (mem_range.mp (ys hi))]
    exact Subtype.property _
  have cm : M.card = n+1 := (card_image_of_injOn (inj.mono (show (Y : Set ℕ) ⊆
    ↑(range S.card) from ys))).trans cy
  have uniform (U : Finset Plane) (um : U ⊆ M) (cu : U.card = 4) :
      decide (Position U) = c := by
    obtain ⟨V,vy,rfl⟩ := subset_image_iff.mp um
    rw [card_image_of_injOn (inj.mono (show (V : Set ℕ) ⊆ ↑(range S.card)
      from vy.trans ys))] at cu
    exact mono V vy cu
  obtain ⟨F,fm,cf⟩ := exists_subset_card_eq (show 5 ≤ M.card by omega)
  obtain ⟨Q,qf,cq,pq⟩ := five (g.sub (fm.trans ms)) cf
  have yes : c = true := (uniform Q (qf.trans fm) cq).symm.trans (decide_eq_true pq)
  have pos : Position M := fourTest (by omega) fun U um cu =>
    of_decide_eq_true ((uniform U um cu).trans yes)
  obtain ⟨T,tm,ct⟩ := exists_subset_card_eq (show n ≤ M.card by omega)
  exact ⟨T,tm.trans ms,ct,pos.sub tm⟩

/-- comb.ramsey.happy-ending.proof, parts (a) and (b) together. -/
theorem both :
    (∀ S : Finset Plane, General S → S.card = 5 → ∃ T ⊆ S, T.card = 4 ∧ Position T) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ N : ℕ, ∀ S : Finset Plane, S.card = N → General S →
      ∃ T ⊆ S, T.card = n ∧ Position T) :=
  ⟨fun _ => five, happyEnding⟩

end Arche.Lessons.Ramsey.HappyEnding
