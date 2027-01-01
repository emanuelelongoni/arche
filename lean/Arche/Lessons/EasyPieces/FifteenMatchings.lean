import Mathlib

/-! Certificate of `m3`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/
set_option maxRecDepth 100000

namespace Arche.Lessons.EasyPieces.FifteenMatchings

abbrev Pair5 := {s : Finset (Fin 5) // s.card = 2}

abbrev Match5 := {m : Finset Pair5 //
    m.card = 2 ∧ ∀ a ∈ m, ∀ b ∈ m, a ≠ b → Disjoint a.1 b.1}

def pairMap (σ : Equiv.Perm (Fin 5)) (p : Pair5) : Pair5 :=
  ⟨p.1.map σ.toEmbedding, by rw [Finset.card_map]; exact p.2⟩

lemma pairMap_symm_apply (σ : Equiv.Perm (Fin 5)) (p : Pair5) :
    pairMap σ.symm (pairMap σ p) = p := by
  ext x
  simp [pairMap]

lemma pairMap_apply_symm (σ : Equiv.Perm (Fin 5)) (p : Pair5) :
    pairMap σ (pairMap σ.symm p) = p := by
  ext x
  simp [pairMap]

def pairPerm (σ : Equiv.Perm (Fin 5)) : Equiv.Perm Pair5 where
  toFun := pairMap σ
  invFun := pairMap σ.symm
  left_inv := pairMap_symm_apply σ
  right_inv := pairMap_apply_symm σ

lemma pairMap_disjoint (σ : Equiv.Perm (Fin 5)) (p q : Pair5)
    (h : Disjoint p.1 q.1) :
    Disjoint (pairMap σ p).1 (pairMap σ q).1 := by
  dsimp [pairMap]
  rw [Finset.disjoint_map]
  exact h

def matchMap (σ : Equiv.Perm (Fin 5)) (m : Match5) : Match5 :=
  ⟨m.1.map (pairPerm σ).toEmbedding, by
    constructor
    · rw [Finset.card_map]
      exact m.2.1
    · intro a ha b hb hab
      rw [Finset.mem_map] at ha hb
      rcases ha with ⟨a0, ha0, rfl⟩
      rcases hb with ⟨b0, hb0, rfl⟩
      have hne : a0 ≠ b0 := by
        intro h
        subst h
        exact hab rfl
      exact pairMap_disjoint σ a0 b0 (m.2.2 a0 ha0 b0 hb0 hne)⟩

lemma matchMap_symm_apply (σ : Equiv.Perm (Fin 5)) (m : Match5) :
    matchMap σ.symm (matchMap σ m) = m := by
  apply Subtype.ext
  ext p
  simp only [matchMap, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, hqp⟩
    change pairMap σ.symm (pairMap σ r) = p at hqp
    rw [pairMap_symm_apply] at hqp
    rw [← hqp]
    exact hr
  · intro hp
    refine ⟨pairMap σ p, ⟨p, hp, rfl⟩, ?_⟩
    simpa [pairPerm] using pairMap_symm_apply σ p

def matchPerm (σ : Equiv.Perm (Fin 5)) : Equiv.Perm Match5 where
  toFun := matchMap σ
  invFun := matchMap σ.symm
  left_inv := matchMap_symm_apply σ
  right_inv := by
    intro m
    simpa using matchMap_symm_apply σ.symm m

lemma pairMap_one (p : Pair5) :
    pairMap (1 : Equiv.Perm (Fin 5)) p = p := by
  apply Subtype.ext
  change p.1.map (1 : Equiv.Perm (Fin 5)).toEmbedding = p.1
  have h : (1 : Equiv.Perm (Fin 5)).toEmbedding =
      Function.Embedding.refl (Fin 5) := by
    ext x
    rfl
  rw [h, Finset.map_refl]

lemma pairMap_mul (σ τ : Equiv.Perm (Fin 5)) (p : Pair5) :
    pairMap (σ * τ) p = pairMap σ (pairMap τ p) := by
  apply Subtype.ext
  change p.1.map (σ * τ).toEmbedding =
    (p.1.map τ.toEmbedding).map σ.toEmbedding
  rw [Finset.map_map]
  congr 1

lemma matchMap_one (m : Match5) :
    matchMap (1 : Equiv.Perm (Fin 5)) m = m := by
  apply Subtype.ext
  ext p
  simp only [matchMap, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨q, hq, hqp⟩
    change pairMap (1 : Equiv.Perm (Fin 5)) q = p at hqp
    rw [pairMap_one] at hqp
    rwa [← hqp]
  · intro hp
    exact ⟨p, hp, pairMap_one p⟩

lemma matchMap_mul (σ τ : Equiv.Perm (Fin 5)) (m : Match5) :
    matchMap (σ * τ) m = matchMap σ (matchMap τ m) := by
  apply Subtype.ext
  ext p
  simp only [matchMap, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨q, hq, hqp⟩
    change pairMap (σ * τ) q = p at hqp
    refine ⟨pairMap τ q, ⟨q, hq, rfl⟩, ?_⟩
    change pairMap σ (pairMap τ q) = p
    rw [← pairMap_mul]
    exact hqp
  · rintro ⟨r, ⟨q, hq, rfl⟩, hqp⟩
    refine ⟨q, hq, ?_⟩
    change pairMap σ (pairMap τ q) = p at hqp
    change pairMap (σ * τ) q = p
    rw [pairMap_mul]
    exact hqp

def matchAction : Equiv.Perm (Fin 5) →* Equiv.Perm Match5 where
  toFun := matchPerm
  map_one' := by
    apply Equiv.ext
    intro m
    exact matchMap_one m
  map_mul' := by
    intro σ τ
    apply Equiv.ext
    intro m
    exact matchMap_mul σ τ m

def mkMatch (p q : Pair5) (hpq : p ≠ q) (hd : Disjoint p.1 q.1) : Match5 :=
  ⟨{p, q}, by
    constructor
    · simp [hpq]
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hab rfl).elim⟩

lemma exists_two_disjoint_pairs (p : Pair5) :
    ∃ q1 q2 : Pair5,
      p ≠ q1 ∧ p ≠ q2 ∧ q1 ≠ q2 ∧
      Disjoint p.1 q1.1 ∧ Disjoint p.1 q2.1 := by
  let C : Finset (Fin 5) := (Finset.univ : Finset (Fin 5)) \ p.1
  have hC : C.card = 3 := by
    have hsub : p.1 ⊆ (Finset.univ : Finset (Fin 5)) := Finset.subset_univ _
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [p.2, Finset.card_univ, Fintype.card_fin] at h
    dsimp [C]
    omega
  rcases Finset.card_eq_three.mp hC with ⟨c, d, e, hcd, hce, hde, hCeq⟩
  have hcC : c ∈ C := by rw [hCeq]; simp
  have hdC : d ∈ C := by rw [hCeq]; simp
  have heC : e ∈ C := by rw [hCeq]; simp
  let q1 : Pair5 := ⟨{c,d}, by simp [hcd]⟩
  let q2 : Pair5 := ⟨{c,e}, by simp [hce]⟩
  have hq1C : q1.1 ⊆ C := by
    change ({c,d} : Finset (Fin 5)) ⊆ C
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hcC
    · exact hdC
  have hq2C : q2.1 ⊆ C := by
    change ({c,e} : Finset (Fin 5)) ⊆ C
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hcC
    · exact heC
  have hdisj1 : Disjoint p.1 q1.1 := by
    rw [Finset.disjoint_left]
    intro x hpx hqx
    have hxC : x ∈ C := hq1C hqx
    dsimp [C] at hxC
    rw [Finset.mem_sdiff] at hxC
    exact hxC.2 hpx
  have hdisj2 : Disjoint p.1 q2.1 := by
    rw [Finset.disjoint_left]
    intro x hpx hqx
    have hxC : x ∈ C := hq2C hqx
    dsimp [C] at hxC
    rw [Finset.mem_sdiff] at hxC
    exact hxC.2 hpx
  have hpq1 : p ≠ q1 := by
    intro hpq
    have hcq : c ∈ q1.1 := by simp [q1]
    have hcp : c ∈ p.1 := by rw [hpq]; exact hcq
    exact (Finset.disjoint_left.mp hdisj1) hcp hcq
  have hpq2 : p ≠ q2 := by
    intro hpq
    have hcq : c ∈ q2.1 := by simp [q2]
    have hcp : c ∈ p.1 := by rw [hpq]; exact hcq
    exact (Finset.disjoint_left.mp hdisj2) hcp hcq
  have hqne : q1 ≠ q2 := by
    intro h
    have hv : q1.1 = q2.1 := congrArg Subtype.val h
    have hdmem : d ∈ q2.1 := by
      rw [← hv]
      simp [q1]
    change d ∈ ({c,e} : Finset (Fin 5)) at hdmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdmem
    rcases hdmem with hdc | hde'
    · exact hcd hdc.symm
    · exact hde hde'
  exact ⟨q1, q2, hpq1, hpq2, hqne, hdisj1, hdisj2⟩

lemma pairMap_eq_of_matchMap_eq {σ τ : Equiv.Perm (Fin 5)}
    (h : ∀ m : Match5, matchMap σ m = matchMap τ m) (p : Pair5) :
    pairMap σ p = pairMap τ p := by
  obtain ⟨q1, q2, hpq1, hpq2, hqne, hd1, hd2⟩ := exists_two_disjoint_pairs p
  let m1 : Match5 := mkMatch p q1 hpq1 hd1
  let m2 : Match5 := mkMatch p q2 hpq2 hd2
  have hmem1 : pairMap σ p ∈ (matchMap τ m1).1 := by
    have hσ : pairMap σ p ∈ (matchMap σ m1).1 := by
      change pairMap σ p ∈ m1.1.map (pairPerm σ).toEmbedding
      exact Finset.mem_map.mpr ⟨p, by simp [m1, mkMatch], rfl⟩
    rwa [h m1] at hσ
  have hmem2 : pairMap σ p ∈ (matchMap τ m2).1 := by
    have hσ : pairMap σ p ∈ (matchMap σ m2).1 := by
      change pairMap σ p ∈ m2.1.map (pairPerm σ).toEmbedding
      exact Finset.mem_map.mpr ⟨p, by simp [m2, mkMatch], rfl⟩
    rwa [h m2] at hσ
  have h1 : pairMap σ p = pairMap τ p ∨ pairMap σ p = pairMap τ q1 := by
    change pairMap σ p ∈ m1.1.map (pairPerm τ).toEmbedding at hmem1
    rw [Finset.mem_map] at hmem1
    rcases hmem1 with ⟨r, hr, hrp⟩
    have hr' : r = p ∨ r = q1 := by
      simpa [m1, mkMatch] using hr
    rcases hr' with rfl | rfl
    · left
      exact (by simpa [pairPerm] using hrp.symm)
    · right
      exact (by simpa [pairPerm] using hrp.symm)
  have h2 : pairMap σ p = pairMap τ p ∨ pairMap σ p = pairMap τ q2 := by
    change pairMap σ p ∈ m2.1.map (pairPerm τ).toEmbedding at hmem2
    rw [Finset.mem_map] at hmem2
    rcases hmem2 with ⟨r, hr, hrp⟩
    have hr' : r = p ∨ r = q2 := by
      simpa [m2, mkMatch] using hr
    rcases hr' with rfl | rfl
    · left
      exact (by simpa [pairPerm] using hrp.symm)
    · right
      exact (by simpa [pairPerm] using hrp.symm)
  by_cases hp : pairMap σ p = pairMap τ p
  · exact hp
  · have hq1 : pairMap σ p = pairMap τ q1 := h1.resolve_left hp
    have hq2 : pairMap σ p = pairMap τ q2 := h2.resolve_left hp
    have hτ : pairMap τ q1 = pairMap τ q2 := hq1.symm.trans hq2
    exact False.elim (hqne ((pairPerm τ).injective hτ))

lemma eq_of_pairMap_eq {σ τ : Equiv.Perm (Fin 5)}
    (h : ∀ p : Pair5, pairMap σ p = pairMap τ p) : σ = τ := by
  apply Equiv.ext
  intro x
  by_contra hne
  have hcard : 1 < Fintype.card (Fin 5) := by simp
  obtain ⟨y, hyx⟩ := Fintype.exists_ne_of_one_lt_card hcard x
  have hpair_y : pairMap σ ⟨{x,y}, by simp [Ne.symm hyx]⟩ =
      pairMap τ ⟨{x,y}, by simp [Ne.symm hyx]⟩ := h _
  have hmem_y : σ x ∈ ({τ x, τ y} : Finset (Fin 5)) := by
    have hv := congrArg Subtype.val hpair_y
    change ({x,y} : Finset (Fin 5)).map σ.toEmbedding =
      ({x,y} : Finset (Fin 5)).map τ.toEmbedding at hv
    have hmem : σ x ∈ ({x,y} : Finset (Fin 5)).map σ.toEmbedding := by
      rw [Finset.mem_map]
      exact ⟨x, by simp, rfl⟩
    rw [hv] at hmem
    simpa using hmem
  have hσx_y : σ x = τ y := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_y
    rcases hmem_y with h | h
    · exact False.elim (hne h)
    · exact h
  let T : Finset (Fin 5) :=
    (Finset.univ : Finset (Fin 5)) \ ({x,y} : Finset (Fin 5))
  have hpaircard : ({x,y} : Finset (Fin 5)).card = 2 := by
    simp [Ne.symm hyx]
  have hTcard : T.card = 3 := by
    have hsub : ({x,y} : Finset (Fin 5)) ⊆ (Finset.univ : Finset (Fin 5)) :=
      Finset.subset_univ _
    have hh := Finset.card_sdiff_add_card_eq_card hsub
    rw [hpaircard, Finset.card_univ, Fintype.card_fin] at hh
    dsimp [T]
    omega
  have hTpos : 0 < T.card := by omega
  obtain ⟨w, hwT⟩ := Finset.card_pos.mp hTpos
  dsimp [T] at hwT
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hwT
  have hwx : w ≠ x := by
    intro h
    exact hwT.2 (Or.inl h)
  have hwy : w ≠ y := by
    intro h
    exact hwT.2 (Or.inr h)
  have hpair_w : pairMap σ ⟨{x,w}, by simp [Ne.symm hwx]⟩ =
      pairMap τ ⟨{x,w}, by simp [Ne.symm hwx]⟩ := h _
  have hmem_w : σ x ∈ ({τ x, τ w} : Finset (Fin 5)) := by
    have hv := congrArg Subtype.val hpair_w
    change ({x,w} : Finset (Fin 5)).map σ.toEmbedding =
      ({x,w} : Finset (Fin 5)).map τ.toEmbedding at hv
    have hmem : σ x ∈ ({x,w} : Finset (Fin 5)).map σ.toEmbedding := by
      rw [Finset.mem_map]
      exact ⟨x, by simp, rfl⟩
    rw [hv] at hmem
    simpa using hmem
  have hσx_w : σ x = τ w := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_w
    rcases hmem_w with h' | h'
    · exact False.elim (hne h')
    · exact h'
  have hτyw : τ y = τ w := by rw [← hσx_y, hσx_w]
  exact hwy (τ.injective hτyw).symm

lemma matchPerm_injective : Function.Injective matchPerm := by
  intro σ τ h
  apply eq_of_pairMap_eq
  intro p
  apply pairMap_eq_of_matchMap_eq _ p
  intro m
  exact congrArg (fun e : Equiv.Perm Match5 => e m) h

lemma matchAction_injective : Function.Injective matchAction := by
  intro σ τ h
  exact matchPerm_injective h

theorem main : Fintype.card Match5 = 15 ∧ Function.Injective matchAction :=
  ⟨by decide, matchAction_injective⟩

end Arche.Lessons.EasyPieces.FifteenMatchings