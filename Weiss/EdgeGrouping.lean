import VertexCuts

open SimpleGraph
namespace WeissGrouping
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (V : Finset (Fin n))

abbrev Old := {e : G.edgeSet // ∀ x ∈ V, x ∉ e.val}
abbrev Centre := {x // x ∈ V}
abbrev Index := Old G V ⊕ Centre V

noncomputable def rep : Finset (Index G V) := by
  classical
  exact (Finset.univ : Finset (Centre V)).map ⟨Sum.inr, Sum.inr_injective⟩

omit [DecidableRel G.Adj] in
theorem mem_rep (i : Index G V) : i ∈ rep G V ↔ ∃ x : Centre V, i = Sum.inr x := by
  classical
  simp [rep,eq_comm]

omit [DecidableRel G.Adj] in
theorem card_rep : (rep G V).card = V.card := by
  classical
  simp [rep]

variable (degree : ∀ x ∈ V, G.degree x = 2)

noncomputable def neigh (x : Centre V) : Fin 2 ≃ G.neighborFinset x.val := by
  apply Equiv.symm
  apply Fintype.equivFinOfCardEq
  rw [Fintype.card_coe, card_neighborFinset_eq_degree]
  exact degree x.val x.prop

noncomputable def forward (t : Blocks (rep G V)) : G.edgeSet := by
  classical
  rcases t with ⟨i,j⟩
  cases i with
  | inl a => exact a.val
  | inr x =>
    have h : Sum.inr x ∈ rep G V := (mem_rep G V _).mpr ⟨x,rfl⟩
    have j' : j.val < 2 := by simpa [h] using j.isLt
    let y := neigh G V degree x ⟨j.val,j'⟩
    exact ⟨s(x.val,y.val),(G.mem_edgeSet).mpr ((G.mem_neighborFinset _ _).mp y.prop)⟩

theorem forward_inl (a : Old G V) (j : slots (rep G V) (Sum.inl a)) :
    forward G V degree ⟨Sum.inl a,j⟩ = a.val := by
  classical
  rfl

theorem forward_inr (x : Centre V) (j : slots (rep G V) (Sum.inr x)) :
    ∃ hj : j.val < 2, (forward G V degree ⟨Sum.inr x,j⟩).val =
      s(x.val,(neigh G V degree x ⟨j.val,hj⟩).val) := by
  classical
  have h : Sum.inr x ∈ rep G V := (mem_rep G V _).mpr ⟨x,rfl⟩
  refine ⟨by simpa [h] using j.isLt, ?_⟩
  rfl

theorem forward_injective (indep : ∀ x y, G.Adj x y → x ∈ V → y ∉ V) : Function.Injective (forward G V degree) := by
  classical
  intro a b eq
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  cases i with
  | inl i =>
    cases k with
    | inl k =>
      have h : i = k := Subtype.ext ((forward_inl G V degree i j).symm.trans
        (eq.trans (forward_inl G V degree k l)))
      subst k
      have hmem : Sum.inl i ∉ rep G V := by simp [mem_rep]
      have hj := j.isLt; have hl := l.isLt
      simp [hmem] at hj hl
      have h' : j = l := Fin.ext (by omega)
      rw [h']
    | inr x =>
      obtain ⟨_, hx⟩ := forward_inr G V degree x l
      have hv : x.val ∈ i.val.val := by
        rw [← congrArg Subtype.val (forward_inl G V degree i j), congrArg Subtype.val eq, hx]
        exact Sym2.mem_mk_left _ _
      exact (i.prop x.val x.prop hv).elim
  | inr x =>
    cases k with
    | inl i =>
      obtain ⟨_, hx⟩ := forward_inr G V degree x j
      have hv : x.val ∈ i.val.val := by
        rw [← congrArg Subtype.val (forward_inl G V degree i l), ← congrArg Subtype.val eq, hx]
        exact Sym2.mem_mk_left _ _
      exact (i.prop x.val x.prop hv).elim
    | inr z =>
      obtain ⟨hj, hx⟩ := forward_inr G V degree x j
      obtain ⟨hl, hz⟩ := forward_inr G V degree z l
      let a := neigh G V degree x ⟨j.val,hj⟩
      let b := neigh G V degree z ⟨l.val,hl⟩
      have h : s(x.val,a.val) = s(z.val,b.val) := hx.symm.trans ((congrArg Subtype.val eq).trans hz)
      rcases Sym2.eq_iff.mp h with h | h
      · have he : x = z := Subtype.ext h.1
        subst z
        have hab : a = b := Subtype.ext h.2
        have hfin := (neigh G V degree x).injective hab
        have hh : j = l := Fin.ext (congrArg (fun q : Fin 2 => q.val) hfin)
        rw [hh]
      · have bad := indep x.val a.val ((G.mem_neighborFinset _ _).mp a.prop) x.prop
        exact (bad (h.2.symm ▸ z.prop)).elim

theorem forward_surjective : Function.Surjective (forward G V degree) := by
  classical
  intro e
  by_cases hold : ∀ x ∈ V, x ∉ e.val
  · let i : Index G V := Sum.inl ⟨e,hold⟩
    have hmem : i ∉ rep G V := by simp [i,mem_rep]
    exact ⟨⟨i,⟨0,by simp [hmem]⟩⟩,rfl⟩
  · push Not at hold
    obtain ⟨v,hv,he⟩ := hold
    obtain ⟨w,hw⟩ := Sym2.mem_iff_exists.mp he
    have adj : G.Adj v w := (G.mem_edgeSet).mp (hw ▸ e.prop)
    let x : Centre V := ⟨v,hv⟩
    let y : G.neighborFinset x.val := ⟨w,(G.mem_neighborFinset _ _).mpr adj⟩
    let t := (neigh G V degree x).symm y
    have hmem : Sum.inr x ∈ rep G V := (mem_rep G V _).mpr ⟨x,rfl⟩
    let j : slots (rep G V) (Sum.inr x) := ⟨t.val,by simpa [hmem] using t.isLt⟩
    obtain ⟨hj,read⟩ := forward_inr G V degree x j
    have ht : (⟨j.val,hj⟩ : Fin 2) = t := Fin.ext rfl
    exact ⟨⟨Sum.inr x,j⟩,Subtype.ext (by rw [read,ht]; simpa [t,y,x] using hw.symm)⟩

noncomputable def grouping (indep : ∀ x y, G.Adj x y → x ∈ V → y ∉ V) : Blocks (rep G V) ≃ G.edgeSet :=
  Equiv.ofBijective (forward G V degree)
    ⟨forward_injective G V degree indep,forward_surjective G V degree⟩

omit [DecidableRel G.Adj] in
theorem oldEnds (x y : Fin n) (hx : x ∉ V) (hy : y ∉ V) :
    ∀ z ∈ V, z ∉ s(x,y) := by
  intro z hz h
  rcases Sym2.mem_iff.mp h with rfl|rfl
  · exact hx hz
  · exact hy hz

noncomputable def indexAt (d : Index G V) (x y : Fin n) : Index G V := by
  classical
  exact if hy : y ∈ V then Sum.inr ⟨y,hy⟩
    else if h : G.Adj x y ∧ x ∉ V then
      Sum.inl ⟨⟨s(x,y),(G.mem_edgeSet).mpr h.1⟩,oldEnds V x y h.2 hy⟩ else d

theorem indexAt_centre (d : Index G V) (x y : Fin n) (hy : y ∈ V) :
    indexAt G V d x y = Sum.inr ⟨y,hy⟩ := by
  classical
  simp [indexAt,hy]

theorem indexAt_old (d : Index G V) (x y : Fin n) (adj : G.Adj x y) (hx : x ∉ V) (hy : y ∉ V) :
    indexAt G V d x y =
      Sum.inl ⟨⟨s(x,y),(G.mem_edgeSet).mpr adj⟩,oldEnds V x y hx hy⟩ := by
  classical
  simp [indexAt,hy,adj,hx]

theorem indexAt_injective (d : Index G V) (x : Fin n) (hx : x ∉ V) :
    Set.InjOn (indexAt G V d x) (G.neighborSet x) := by
  classical
  intro y ha z hb eq
  by_cases hy : y ∈ V <;> by_cases hz : z ∈ V
  · rw [indexAt_centre G V d x y hy,indexAt_centre G V d x z hz] at eq
    exact congrArg Subtype.val (Sum.inr.inj eq)
  · rw [indexAt_centre G V d x y hy,indexAt_old G V d x z hb hx hz] at eq
    cases eq
  · rw [indexAt_old G V d x y ha hx hy,indexAt_centre G V d x z hz] at eq
    cases eq
  · rw [indexAt_old G V d x y ha hx hy,indexAt_old G V d x z hb hx hz] at eq
    have h := congrArg (fun e : Old G V => e.val.val) (Sum.inl.inj eq)
    rcases Sym2.eq_iff.mp h with h|h
    · exact h.2
    · exact h.2.trans h.1

include degree in
theorem twoNeighbours (y : Centre V) (x z : Fin n) (a : G.Adj y.val x)
    (b : G.Adj y.val z) (ne : z ≠ x) (q : G.neighborFinset y.val) : q.val = x ∨ q.val = z := by
  classical
  have h : ({x,z} : Finset (Fin n)) ⊆ G.neighborFinset y.val := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact (G.mem_neighborFinset _ _).mpr a
    · exact (G.mem_neighborFinset _ _).mpr b
  have card : ({x,z} : Finset (Fin n)).card = (G.neighborFinset y.val).card := by
    rw [card_neighborFinset_eq_degree,degree _ y.prop]
    simp [Ne.symm ne]
  have eq := Finset.eq_of_subset_of_card_le h card.ge
  simpa [← eq] using q.prop

include degree in
/-- Two nonadjacent degree-two centres cannot coexist with two degree-four
    vertices each adjacent to at most one centre in a half graph. -/
theorem exclude_four_pair (card : V.card = 2)
    (indep : ∀ x y, G.Adj x y → x ∈ V → y ∉ V)
    (u v : Fin n) (ne : u ≠ v) (du : G.degree u = 4) (dv : G.degree v = 4)
    (bu : (G.neighborFinset u ∩ V).card ≤ 1) (bv : (G.neighborFinset v ∩ V).card ≤ 1) :
    ¬ weissHalf G := by
  classical
  let : Fintype (Index G V) := Fintype.ofFinite _
  have ex : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c,hc⟩ := ex
  let d : Index G V := Sum.inr ⟨c,hc⟩
  let R := rep G V
  let e := grouping G V degree indep
  have outside (x : Fin n) (dx : G.degree x = 4) : x ∉ V := by
    intro hx
    have := degree x hx
    omega
  refine weiss_four_vertices G V R e ((card_rep G V).trans card) u v ne
    (outside u du) (outside v dv) du dv bu bv indep ?_ (indexAt G V d)
    (indexAt_injective G V d) ?_ ?_ ?_
  · intro i hi
    obtain ⟨x,rfl⟩ := (mem_rep G V i).mp hi
    refine ⟨x.val,?_⟩
    intro y h
    let q : G.neighborFinset x.val := ⟨y,(G.mem_neighborFinset _ _).mpr h⟩
    let t := (neigh G V degree x).symm q
    let j : slots R (Sum.inr x) := ⟨t.val,by simpa [R,hi] using t.isLt⟩
    obtain ⟨hj,read⟩ := forward_inr G V degree x j
    have ht : (⟨j.val,hj⟩ : Fin 2) = t := Fin.ext rfl
    refine ⟨j,?_⟩
    change (forward G V degree ⟨Sum.inr x,j⟩).val = _
    rw [read,ht]
    simp [t,q]
  · intro x hx y h
    by_cases hy : y ∈ V
    · rw [indexAt_centre G V d x y hy]
      exact iff_of_true ((mem_rep G V _).mpr ⟨⟨y,hy⟩,rfl⟩) hy
    · rw [indexAt_old G V d x y h hx hy]
      simp [R,mem_rep,hy]
  · intro x hx y h hy j
    generalize eq : indexAt G V d x y = i at j ⊢
    rw [indexAt_old G V d x y h hx hy] at eq
    subst i
    rfl
  · intro x hx y h hy z hz ne' j
    generalize eq : indexAt G V d x y = i at j ⊢
    rw [indexAt_centre G V d x y hy] at eq
    subst i
    let a : Centre V := ⟨y,hy⟩
    obtain ⟨hj,read⟩ := forward_inr G V degree a j
    change (forward G V degree ⟨Sum.inr a,j⟩).val = s(y,x) ∨ _
    have hq := twoNeighbours G V degree a x z h.symm hz ne' (neigh G V degree a ⟨j.val,hj⟩)
    rcases hq with hq|hq
    · left; rw [read,hq]
    · right
      change (forward G V degree ⟨Sum.inr a,j⟩).val = s(y,z)
      rw [read,hq]

end WeissGrouping

/-- An isolation event already using all the allowed failure mass leaves
    no room for any other cut event containing a distinct draw. -/
theorem strict_cut_mass {E : Type} [Fintype E] [DecidableEq E]
    (R A B : Finset E) (ha : A.card = 4) (hr : (A ∩ R).card = 2)
    (extra : ∃ i ∈ A, i ∉ B) :
    (1/9 : ℚ) < coreMass R (offEvent R A ∪ offEvent R B) := by
  classical
  have hmass : coreMass R (offEvent R A) = 1/9 := by
    have hs := Finset.card_sdiff_add_card_inter A R
    rw [off_product,hr,show (A \ R).card = 2 by omega]
    norm_num
  obtain ⟨i,hi,hib⟩ := extra
  have pos (j : E) : 0 < coreOff R j := by
    unfold coreOff; split <;> decide
  have lt (j : E) : coreOff R j < coreStates R j := by
    unfold coreOff coreStates; split <;> decide
  let t : CoreDraw R := fun j => ⟨if j = i then coreOff R j else 0,
    by split <;> have := lt j <;> have := pos j <;> omega⟩
  have tb : t ∈ offEvent R B := by
    intro j hj
    have ne : j ≠ i := fun e => hib (e ▸ hj)
    simpa [t,ne] using pos j
  have ta : t ∉ offEvent R A := by
    intro h
    have bad := h i hi
    simp [t] at bad
  have sub : offEvent R A ⊂ offEvent R A ∪ offEvent R B := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left,?_⟩
    intro eq
    exact ta (eq ▸ (Or.inr tb : t ∈ offEvent R A ∪ offEvent R B))
  have hc := Set.ncard_lt_ncard sub
  have hn : 0 < Fintype.card (CoreDraw R) := Fintype.card_pos_iff.mpr ⟨t⟩
  rw [← hmass,coreMass,coreMass]
  exact (div_lt_div_iff_of_pos_right (by exact_mod_cast hn)).mpr (by exact_mod_cast hc)

namespace WeissGrouping
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (V : Finset (Fin n))
variable (degree : ∀ x ∈ V, G.degree x = 2)
variable (indep : ∀ x y, G.Adj x y → x ∈ V → y ∉ V)

include degree indep in
theorem exclude_common_four (card : V.card = 2) (u : Fin n) (du : G.degree u = 4)
    (allAdj : ∀ x ∈ V, G.Adj u x) : ¬ weissHalf G := by
  classical
  intro half
  let : Fintype (Index G V) := Fintype.ofFinite _
  have ex : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c,hc⟩ := ex
  let d : Index G V := Sum.inr ⟨c,hc⟩
  let R := rep G V
  let e := grouping G V degree indep
  let idx := indexAt G V d
  let A := (G.neighborFinset u).image (idx u)
  have hu : u ∉ V := fun m => by have := degree u m; omega
  have sub : V ⊆ G.neighborFinset u := fun x hx => (G.mem_neighborFinset _ _).mpr (allAdj x hx)
  have two : (G.neighborFinset u \ V).card = 2 := by
    rw [Finset.card_sdiff_of_subset sub,card_neighborFinset_eq_degree,du,card]
  obtain ⟨w,hw,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1 < (G.neighborFinset u \ V).card by omega)
  have wk := Finset.mem_sdiff.mp hw
  have vk := Finset.mem_sdiff.mp hv
  have uw := (G.mem_neighborFinset _ _).mp wk.1
  have uv := (G.mem_neighborFinset _ _).mp vk.1
  let B := (G.neighborFinset v).image (idx v)
  have extra : ∃ i ∈ A, i ∉ B := by
    refine ⟨idx u w,Finset.mem_image.mpr ⟨w,wk.1,rfl⟩,?_⟩
    intro m
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp m
    have vz := (G.mem_neighborFinset _ _).mp hz
    change indexAt G V d v z = indexAt G V d u w at eq
    rw [indexAt_old G V d u w uw hu wk.2] at eq
    by_cases h : z ∈ V
    · rw [indexAt_centre G V d v z h] at eq
      cases eq
    · rw [indexAt_old G V d v z vz vk.2 h] at eq
      have he := congrArg (fun a : Old G V => a.val.val) (Sum.inl.inj eq)
      rcases Sym2.eq_iff.mp he with a|a
      · exact uv.ne a.1.symm
      · exact ne a.1.symm
  have old (x : Fin n) (hx : x ∉ V) (y : Fin n) (hy : G.Adj x y) (notc : y ∉ V)
      (j : slots R (idx x y)) : (e ⟨idx x y,j⟩).val = s(x,y) := by
    generalize eq : idx x y = i at j ⊢
    change indexAt G V d x y = i at eq
    rw [indexAt_old G V d x y hy hx notc] at eq
    subst i
    rfl
  have pair (x : Fin n) (y : Fin n) (h : G.Adj x y) (hy : y ∈ V)
      (z : Fin n) (hz : G.Adj y z) (nz : z ≠ x) (j : slots R (idx x y)) :
      (e ⟨idx x y,j⟩).val = s(y,x) ∨ (e ⟨idx x y,j⟩).val = s(y,z) := by
    generalize eq : idx x y = i at j ⊢
    change indexAt G V d x y = i at eq
    rw [indexAt_centre G V d x y hy] at eq
    subst i
    let a : Centre V := ⟨y,hy⟩
    obtain ⟨hj,read⟩ := forward_inr G V degree a j
    change (forward G V degree ⟨Sum.inr a,j⟩).val = s(y,x) ∨
      (forward G V degree ⟨Sum.inr a,j⟩).val = s(y,z)
    rw [read]
    rcases twoNeighbours G V degree a x z h.symm hz nz (neigh G V degree a ⟨j.val,hj⟩) with hh|hh
    · exact Or.inl (congrArg (fun q => s(y,q)) hh)
    · exact Or.inr (congrArg (fun q => s(y,q)) hh)
  have a := vertex_cut_data G V R e u hu v vk.2 uv.ne (idx u)
    (indexAt_injective G V d u hu) (old u hu) (pair u)
  have b := vertex_cut_data G V R e v vk.2 u hu uv.ne.symm (idx v)
    (indexAt_injective G V d v vk.2) (old v vk.2) (pair v)
  have ra : (A ∩ R).card = 2 := by
    have eqa : A ∩ R = R := Finset.inter_eq_right.mpr (by
      intro i hi
      obtain ⟨x,rfl⟩ := (mem_rep G V i).mp hi
      exact Finset.mem_image.mpr ⟨x.val,sub x.prop,indexAt_centre G V d u x.val x.prop⟩)
    rw [eqa,card_rep,card]
  have live (H : SimpleGraph (Fin n)) (hh : H ∈ weissConnectedSpanning G) (i : Index G V) (hi : i ∈ R) :
      ∃ j, (e ⟨i,j⟩).val ∈ H.edgeSet := by
    obtain ⟨x,rfl⟩ := (mem_rep G V i).mp hi
    have : Nontrivial (Fin n) := ⟨⟨u,v,uv.ne⟩⟩
    obtain ⟨y,h⟩ := hh.2.preconnected.exists_adj_of_nontrivial x.val
    let q : G.neighborFinset x.val := ⟨y,(G.mem_neighborFinset _ _).mpr (hh.1 h)⟩
    let t := (neigh G V degree x).symm q
    let j : slots R (Sum.inr x) := ⟨t.val,by simpa [R,hi] using t.isLt⟩
    obtain ⟨hj,read⟩ := forward_inr G V degree x j
    have ht : (⟨j.val,hj⟩ : Fin 2) = t := Fin.ext rfl
    refine ⟨j,?_⟩
    change (forward G V degree ⟨Sum.inr x,j⟩).val ∈ H.edgeSet
    rw [read,ht]
    simpa [t,q] using (H.mem_edgeSet).mpr h
  obtain ⟨f,inj,spec⟩ := core_injection G R e live
  have good (H : SimpleGraph (Fin n)) (hh : H ∈ weissConnectedSpanning G) :
      f H ∉ offEvent R A ∪ offEvent R B := by
    have avoid (S : Finset (Index G V)) (p : Fin n → Bool)
        (sides : ∃ x y, x ∉ V ∧ y ∉ V ∧ p x ≠ p y)
        (single : ∀ x y, G.Adj x y → x ∉ V → y ∉ V → p x ≠ p y →
          ∃ i ∈ S, ∀ j, (e ⟨i,j⟩).val = s(x,y))
        (double : ∀ x y z, G.Adj x y → G.Adj x z → x ∈ V → p y ≠ p z →
          ∃ i ∈ S, ∀ j, (e ⟨i,j⟩).val = s(x,y) ∨ (e ⟨i,j⟩).val = s(x,z)) :
        f H ∉ offEvent R S := by
      let Q := ∃ i ∈ S, ∀ j, (e ⟨i,j⟩).val ∈ H.edgeSet
      obtain ⟨p',np,hp⟩ := lift_cut G H hh.1 V p sides indep Q
        (fun x y h hx hy diff => by
          obtain ⟨i,hi,read⟩ := single x y (hh.1 h) hx hy diff
          exact ⟨i,hi,fun j => read j ▸ (H.mem_edgeSet).mpr h⟩)
        (fun x y z h h' hx diff => by
          obtain ⟨i,hi,read⟩ := double x y z (hh.1 h) (hh.1 h') hx diff
          exact ⟨i,hi,fun j => (read j).elim (fun eq => eq ▸ (H.mem_edgeSet).mpr h)
            (fun eq => eq ▸ (H.mem_edgeSet).mpr h')⟩)
      obtain ⟨x,y,adj,diff⟩ := crossing H hh.2 p' np
      obtain ⟨i,hi,hit⟩ := hp x y adj diff
      exact fun off => (spec H hh i).mp (off i hi) hit
    obtain ⟨p,hp,s,t⟩ := a.2
    obtain ⟨q,hq,s',t'⟩ := b.2
    exact fun h => h.elim (avoid A p hp s t) (avoid B q hq s' t')
  exact (not_lt_of_ge (core_bridge G R ((card_rep G V).trans card) e _ f good inj half))
    (strict_cut_mass R A B (a.1.trans du) ra extra)

include degree indep in
theorem at_most_one_four (card : V.card = 2) (half : weissHalf G) :
    ((Finset.univ : Finset (Fin n)).filter (fun u => G.degree u = 4)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro u hu v hv
  by_contra ne
  have du := (Finset.mem_filter.mp hu).2
  have dv := (Finset.mem_filter.mp hv).2
  have bound (x : Fin n) (dx : G.degree x = 4) : (G.neighborFinset x ∩ V).card ≤ 1 := by
    by_contra bad
    have sub : G.neighborFinset x ∩ V ⊆ V := Finset.inter_subset_right
    have eq : G.neighborFinset x ∩ V = V :=
      Finset.eq_of_subset_of_card_le sub (by omega)
    apply exclude_common_four G V degree indep card x dx _ half
    intro y hy
    have hm : y ∈ G.neighborFinset x ∩ V := by rw [eq]; exact hy
    exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hm).1
  exact exclude_four_pair G V degree card indep u v ne du dv (bound u du) (bound v dv) half

end WeissGrouping
