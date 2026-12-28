import AdjacentDegreeTwo
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open SimpleGraph

namespace WeissComplement

theorem exists_connected_pair_of_half_of_missing_edge {n : ℕ} (G : SimpleGraph (Fin n))
    (half : weissHalf G) {u w : Fin n} (ne : u ≠ w) (missing : ¬ G.Adj u w) :
    ∃ H ≤ G, H.Connected ∧ (G \ H).Connected := by
  classical
  by_contra! noPair
  let K : SimpleGraph (Fin n) := G ⊓ fromRel (fun x _ => x = u)
  have hK : K ≤ G := inf_le_left
  have edgeK (x y : Fin n) : K.Adj x y ↔ G.Adj x y ∧ (x = u ∨ y = u) := by
    change (G.Adj x y ∧ (fromRel (fun x _ => x = u)).Adj x y) ↔ _
    rw [fromRel_adj]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.ne,h.2⟩⟩
  have hnoK : ¬ K.Connected := by
    intro hc
    obtain ⟨x,hx⟩ := WeissAdjacent.adj_of_connected hc ne.symm
    have h := (edgeK w x).mp hx
    have eq := h.2.resolve_left ne.symm
    exact missing (eq ▸ h.1.symm)
  have hnoComp : ¬ (G \ K).Connected := by
    intro hc
    obtain ⟨x,hx⟩ := WeissAdjacent.adj_of_connected hc ne
    have h := (sdiff_adj _ _ _ _).mp hx
    exact h.2 ((edgeK u x).mpr ⟨h.1,.inl rfl⟩)
  exact (WeissAdjacent.strict_complement G noPair K hK hnoK hnoComp).ne half

theorem top_connected_pair {n : ℕ} (hn : 4 ≤ n) :
    ∃ H : SimpleGraph (Fin n), H.Connected ∧ ((⊤ : SimpleGraph (Fin n)) \ H).Connected := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  let R := fun x y : Fin n => (x = a ∧ y ≠ c ∧ y ≠ d) ∨
    (x = b ∧ y = c) ∨ (x = c ∧ y = d)
  let H := fromRel R
  let J := (⊤ : SimpleGraph (Fin n)) \ H
  have ne_ab : a ≠ b := by intro e; have h := congrArg Fin.val e; dsimp [a,b,c,d] at h; omega
  have ne_ac : a ≠ c := by intro e; have h := congrArg Fin.val e; dsimp [a,b,c,d] at h; omega
  have ne_ad : a ≠ d := by intro e; have h := congrArg Fin.val e; dsimp [a,b,c,d] at h; omega
  have ne_bc : b ≠ c := by intro e; have h := congrArg Fin.val e; dsimp [a,b,c,d] at h; omega
  have ne_bd : b ≠ d := by intro e; have h := congrArg Fin.val e; dsimp [a,b,c,d] at h; omega
  have ne_cd : c ≠ d := by intro e; have h := congrArg Fin.val e; dsimp [a,b,c,d] at h; omega
  have h_ab : H.Adj a b := (fromRel_adj _ _ _).mpr ⟨ne_ab,.inl (.inl ⟨rfl,ne_bc,ne_bd⟩)⟩
  have h_bc : H.Adj b c := (fromRel_adj _ _ _).mpr ⟨ne_bc,.inl (.inr (.inl ⟨rfl,rfl⟩))⟩
  have h_cd : H.Adj c d := (fromRel_adj _ _ _).mpr ⟨ne_cd,.inl (.inr (.inr ⟨rfl,rfl⟩))⟩
  have h_c : H.Reachable a c := h_ab.reachable.trans h_bc.reachable
  have h_d : H.Reachable a d := h_c.trans h_cd.reachable
  have rH (x : Fin n) : H.Reachable a x := by
    by_cases hxa : x = a
    · subst x; exact .rfl
    by_cases hxc : x = c
    · subst x; exact h_c
    by_cases hxd : x = d
    · subst x; exact h_d
    exact ((fromRel_adj R a x).mpr ⟨Ne.symm hxa,.inl (.inl ⟨rfl,hxc,hxd⟩)⟩).reachable
  have jAdj (x y : Fin n) (ne : x ≠ y) (h : ¬ R x y) (h' : ¬ R y x) : J.Adj x y := by
    apply (sdiff_adj _ _ _ _).mpr
    exact ⟨(top_adj _ _).mpr ne, fun hxy => ((fromRel_adj R x y).mp hxy).2.elim h h'⟩
  have j_ac : J.Adj a c := jAdj a c ne_ac
    (by simp [R,ne_ab,ne_ac,ne_cd])
    (by simp [R,Ne.symm ne_ac,Ne.symm ne_bc,ne_ad])
  have j_ad : J.Adj a d := jAdj a d ne_ad
    (by simp [R,ne_ab,ne_ac]) (by simp [R,Ne.symm ne_ad,Ne.symm ne_bd,Ne.symm ne_cd])
  have j_db : J.Adj d b := jAdj d b (Ne.symm ne_bd)
    (by simp [R,Ne.symm ne_ad,Ne.symm ne_bd,Ne.symm ne_cd])
    (by simp [R,Ne.symm ne_ab,ne_bc,Ne.symm ne_cd])
  have j_b : J.Reachable a b := j_ad.reachable.trans j_db.reachable
  have rJ (x : Fin n) : J.Reachable a x := by
    by_cases ha : x = a
    · subst x; exact .rfl
    by_cases hb : x = b
    · subst x; exact j_b
    by_cases hc : x = c
    · subst x; exact j_ac.reachable
    by_cases hd : x = d
    · subst x; exact j_ad.reachable
    have j_bx : J.Adj b x := jAdj b x (Ne.symm hb)
      (by simp [R,Ne.symm ne_ab,ne_bc,hc]) (by simp [R,ha,hb,hc])
    exact j_b.trans j_bx.reachable
  let : Nonempty (Fin n) := ⟨a⟩
  exact ⟨H,⟨fun x y => (rH x).symm.trans (rH y)⟩,⟨fun x y => (rJ x).symm.trans (rJ y)⟩⟩

theorem exists_connected_pair_of_half {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (half : weissHalf G) : ∃ H ≤ G, H.Connected ∧ (G \ H).Connected := by
  classical
  by_cases h : G = ⊤
  · subst G
    obtain ⟨H,hc,hj⟩ := top_connected_pair hn
    exact ⟨H,le_top,hc,hj⟩
  · have hex : ∃ u w : Fin n, u ≠ w ∧ ¬ G.Adj u w := by
      by_contra! none
      apply h
      ext u w
      rw [top_adj]
      exact ⟨Adj.ne,none u w⟩
    obtain ⟨u,w,ne,missing⟩ := hex
    exact exists_connected_pair_of_half_of_missing_edge G half ne missing

theorem two_edge_disjoint_spanning_trees {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) (half : weissHalf G) :
    ∃ T U : SimpleGraph (Fin n), T ≤ G ∧ U ≤ G ∧
      T.IsTree ∧ U.IsTree ∧ Disjoint T.edgeSet U.edgeSet := by
  obtain ⟨H,hHG,hH,hJ⟩ := exists_connected_pair_of_half hn G half
  obtain ⟨T,hTH,hT⟩ := hH.exists_isTree_le
  obtain ⟨U,hUJ,hU⟩ := hJ.exists_isTree_le
  refine ⟨T,U,hTH.trans hHG,hUJ.trans sdiff_le,hT,hU,Set.disjoint_left.mpr ?_⟩
  intro e heT heU
  have heH := (edgeSet_subset_edgeSet.mpr hTH) heT
  have heJ := (edgeSet_subset_edgeSet.mpr hUJ) heU
  rw [edgeSet_sdiff] at heJ
  exact heJ.2 heH

theorem edge_count_at_least_twice_pred {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) (half : weissHalf G) :
    2 * (n - 1) ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨T,U,hTG,hUG,hT,hU,disj⟩ := two_edge_disjoint_spanning_trees hn G half
  have size (J : SimpleGraph (Fin n)) (tr : J.IsTree) : J.edgeSet.ncard = n - 1 := by
    have ht := tr.card_edgeFinset
    rw [Fintype.card_fin] at ht
    have eq : J.edgeSet.ncard = J.edgeFinset.card := by
      rw [← Set.ncard_coe_finset,coe_edgeFinset]
    omega
  have sub : T.edgeSet ∪ U.edgeSet ⊆ G.edgeSet :=
    Set.union_subset (edgeSet_subset_edgeSet.mpr hTG) (edgeSet_subset_edgeSet.mpr hUG)
  have h := Set.ncard_le_ncard sub
  rw [Set.ncard_union_eq disj, size T hT, size U hU] at h
  omega

end WeissComplement
