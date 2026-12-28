import CoreCount
import Mathlib.Data.Fintype.Sigma

open SimpleGraph
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ}

abbrev slots (R : Finset E) (i : E) := Fin (if i ∈ R then 2 else 1)
abbrev Blocks (R : Finset E) := Σ i, slots R i

theorem block_total (R : Finset E) (h : R.card = 2) :
    9 * 2 ^ Fintype.card (Blocks R) = 16 * Fintype.card (CoreDraw R) := by
  rw [Fintype.card_sigma, Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_sdiff (Finset.subset_univ R), ← Finset.prod_sdiff (Finset.subset_univ R)]
  have out : (∑ i ∈ Finset.univ \ R, if i ∈ R then 2 else 1) = (Finset.univ \ R).card := by
    calc
      _ = ∑ _i ∈ Finset.univ \ R, 1 := Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
      _ = _ := by simp
  have a : (∑ i ∈ R, if i ∈ R then 2 else 1) = 4 := by
    calc
      _ = ∑ _i ∈ R, 2 := Finset.sum_congr rfl fun i hi => by simp [hi]
      _ = 4 := by simp [h]
  have b : (∏ i ∈ Finset.univ \ R, coreStates R i) = 2 ^ (Finset.univ \ R).card := by
    rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun i hi => by simp [coreStates,(Finset.mem_sdiff.mp hi).2]
  have c : (∏ i ∈ R, coreStates R i) = 9 := by
    calc
      _ = ∏ _i ∈ R, 3 := Finset.prod_congr rfl fun i hi => by simp [coreStates,hi]
      _ = 9 := by simp [h]
  rw [out,a,b,c,pow_add]; omega

theorem graph_total (G : SimpleGraph (Fin n)) : (weissSpanning G).ncard = 2 ^ G.edgeSet.ncard := by
  let e : weissSpanning G ≃ (𝒫 G.edgeSet : Set (Set (Sym2 (Fin n)))) := {
    toFun := fun H => ⟨H.val.edgeSet, edgeSet_subset_edgeSet.mpr H.prop⟩
    invFun := fun s => ⟨fromEdgeSet s.val, (fromEdgeSet_le G).mpr (Set.sdiff_subset.trans s.prop)⟩
    left_inv := fun H => Subtype.ext (fromEdgeSet_edgeSet H.val)
    right_inv := fun s => Subtype.ext (by
      change (fromEdgeSet s.val).edgeSet = s.val
      rw [edgeSet_fromEdgeSet]
      exact Set.Subset.antisymm Set.sdiff_subset fun x hx =>
        ⟨hx, G.edgeSet_subset_compl_diagSet (s.prop hx)⟩) }
  exact (Set.ncard_congr' e).trans (Set.ncard_powerset _)

theorem core_bridge (G : SimpleGraph (Fin n)) (R : Finset E) (h : R.card = 2)
    (e : Blocks R ≃ G.edgeSet) (D : Set (CoreDraw R))
    (encode : SimpleGraph (Fin n) → CoreDraw R)
    (good : ∀ H ∈ weissConnectedSpanning G, encode H ∉ D)
    (inj : Set.InjOn encode (weissConnectedSpanning G)) (half : weissHalf G) :
    coreMass R D ≤ 1/9 := by
  have m := Set.ncard_le_ncard_of_injOn (t := Dᶜ) encode good inj
  rw [show Dᶜ = Set.univ \ D by ext; simp, Set.ncard_sdiff (Set.subset_univ D), Set.ncard_univ, Nat.card_eq_fintype_card] at m
  have d := Set.ncard_le_ncard (Set.subset_univ D)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at d
  have b := block_total R h
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_coe_set_eq] at b
  rw [weissHalf, graph_total] at half
  have pos : 0 < Fintype.card (CoreDraw R) := by
    have : 0 < 2 ^ G.edgeSet.ncard := pow_pos (by decide) _
    omega
  rw [coreMass, div_le_div_iff₀ (by exact_mod_cast pos) (by norm_num)]
  exact_mod_cast (show D.ncard * 9 ≤ 1 * Fintype.card (CoreDraw R) by omega)

def blockRank (r a b : Prop) [Decidable r] [Decidable a] [Decidable b] : ℕ :=
  if r then (if a then (if b then 2 else 0) else 1) else (if a then 1 else 0)

omit [Fintype E] in
theorem rank_spec (R : Finset E) (i : E) (P : slots R i → Prop) [DecidablePred P]
    (live : i ∈ R → ∃ j, P j) :
    let k := blockRank (i ∈ R) (∃ j, P j ∧ j.val = 0) (∃ j, P j ∧ j.val = 1)
    (k < coreOff R i ↔ ¬ ∀ j, P j) ∧
    ∀ j, P j ↔ if i ∈ R then (if j.val = 0 then k ≠ 1 else k ≠ 0) else k = 1 := by
  classical
  dsimp only
  by_cases hr : i ∈ R
  · obtain ⟨q,hq⟩ := live hr
    have lim (j : slots R i) : j.val < 2 := by simpa [slots,hr] using j.isLt
    have zero (j : slots R i) (h : j.val = 0) : (∃ l, P l ∧ l.val = 0) ↔ P j :=
      ⟨fun ⟨l,hl,he⟩ => (Fin.ext (he.trans h.symm) : l = j) ▸ hl, fun hp => ⟨j,hp,h⟩⟩
    have one (j : slots R i) (h : j.val = 1) : (∃ l, P l ∧ l.val = 1) ↔ P j :=
      ⟨fun ⟨l,hl,he⟩ => (Fin.ext (he.trans h.symm) : l = j) ▸ hl, fun hp => ⟨j,hp,h⟩⟩
    have pos : (∃ l, P l ∧ l.val = 0) ∨ (∃ l, P l ∧ l.val = 1) := by
      rcases show q.val = 0 ∨ q.val = 1 by have := lim q; omega with h|h
      · exact .inl ⟨q,hq,h⟩
      · exact .inr ⟨q,hq,h⟩
    have full : (∀ j, P j) ↔ (∃ j, P j ∧ j.val = 0) ∧ (∃ j, P j ∧ j.val = 1) := by
      constructor
      · intro f
        exact ⟨⟨⟨0,by simp [hr]⟩,f _,rfl⟩,⟨⟨1,by simp [hr]⟩,f _,rfl⟩⟩
      · rintro ⟨a,b⟩ j
        have := lim j
        by_cases h : j.val = 0
        · exact (zero j h).mp a
        · exact (one j (by omega)).mp b
    by_cases a : ∃ j, P j ∧ j.val = 0 <;> by_cases b : ∃ j, P j ∧ j.val = 1 <;>
      simp only [blockRank,coreOff,hr,ite_true,ite_false,full,a,b] <;>
      constructor <;> try (norm_num; done)
    all_goals
      intro j
      have := lim j
      by_cases h : j.val = 0
      · rw [← zero j h]; simp only [h,ite_true,a]; norm_num
      · rw [← one j (by omega)]; simp only [h,ite_false,b]; norm_num
        all_goals exact (pos.elim a b).elim
  · have lim (j : slots R i) : j.val = 0 := by
      have h : j.val < 1 := by simpa [slots,hr] using j.isLt
      omega
    have ex : (∃ j, P j ∧ j.val = 0) ↔ ∃ j, P j := by simp [lim]
    constructor
    · simp only [blockRank,coreOff,hr,ite_false,ex]; split_ifs <;> simp_all
    · intro j
      have eq : (∃ l, P l) ↔ P j := ⟨fun ⟨l,hl⟩ =>
        (Fin.ext ((lim l).trans (lim j).symm) : l = j) ▸ hl, fun hp => ⟨j,hp⟩⟩
      simp only [blockRank,hr,ite_false,ex,eq]; split_ifs <;> simp_all

omit [Fintype E] in
/-- Direct encoding of connected spanning graphs, without assuming independence
    or any connectivity equivalence for a graph after suppressing vertices. -/
theorem core_injection (G : SimpleGraph (Fin n)) (R : Finset E) (e : Blocks R ≃ G.edgeSet)
    (live : ∀ H ∈ weissConnectedSpanning G, ∀ i ∈ R, ∃ j, (e ⟨i,j⟩).val ∈ H.edgeSet) :
    ∃ f : SimpleGraph (Fin n) → CoreDraw R, Set.InjOn f (weissConnectedSpanning G) ∧
      ∀ H ∈ weissConnectedSpanning G, ∀ i, (f H i).val < coreOff R i ↔
        ¬ ∀ j, (e ⟨i,j⟩).val ∈ H.edgeSet := by
  classical
  let P := fun (H : SimpleGraph (Fin n)) (i : E) (j : slots R i) => (e ⟨i,j⟩).val ∈ H.edgeSet
  let f : SimpleGraph (Fin n) → CoreDraw R := fun H i =>
    ⟨blockRank (i ∈ R) (∃ j, P H i j ∧ j.val = 0) (∃ j, P H i j ∧ j.val = 1), by
      unfold blockRank coreStates
      by_cases a : i ∈ R <;> by_cases b : ∃ j, P H i j ∧ j.val = 0 <;>
        by_cases c : ∃ j, P H i j ∧ j.val = 1 <;> simp only [a,b,c,ite_true,ite_false] <;> decide⟩
  have spec (H : SimpleGraph (Fin n)) (h : H ∈ weissConnectedSpanning G) (i : E) :
      ((f H i).val < coreOff R i ↔ ¬ ∀ j, P H i j) ∧
      ∀ j, P H i j ↔ if i ∈ R then (if j.val = 0 then (f H i).val ≠ 1 else (f H i).val ≠ 0)
        else (f H i).val = 1 := rank_spec R i (P H i) (live H h i)
  refine ⟨f,?_,fun H h i => (spec H h i).1⟩
  intro H h J k eq
  apply edgeSet_inj.mp
  ext z
  by_cases hz : z ∈ G.edgeSet
  · obtain ⟨⟨i,j⟩,he⟩ := e.surjective ⟨z,hz⟩
    have left := (spec H h i).2 j
    rw [eq] at left
    have same := left.trans ((spec J k i).2 j).symm
    simpa only [P,he] using same
  · exact iff_of_false (fun a => hz (edgeSet_subset_edgeSet.mpr h.1 a))
      (fun a => hz (edgeSet_subset_edgeSet.mpr k.1 a))

theorem weiss_block_exclusion (G : SimpleGraph (Fin n)) (R A B : Finset E)
    (h : R.card = 2) (e : Blocks R ≃ G.edgeSet)
    (hA : A.card = 4) (hB : B.card = 4)
    (tA : (A ∩ R).card ≤ 1) (tB : (B ∩ R).card ≤ 1)
    (old : ((A ∩ B) \ R).card ≤ 1) (new : (A ∩ B ∩ R).card ≤ 1)
    (live : ∀ H ∈ weissConnectedSpanning G, ∀ i ∈ R, ∃ j, (e ⟨i,j⟩).val ∈ H.edgeSet)
    (hit : ∀ H ∈ weissConnectedSpanning G, ∀ S ∈ ({A,B} : Finset (Finset E)),
      ∃ i ∈ S, ∀ j, (e ⟨i,j⟩).val ∈ H.edgeSet) : ¬ weissHalf G := by
  intro half
  obtain ⟨f,inj,spec⟩ := core_injection G R e live
  have good (H : SimpleGraph (Fin n)) (hh : H ∈ weissConnectedSpanning G) :
      f H ∉ offEvent R A ∪ offEvent R B := by
    have avoid (S : Finset E) (hs : S ∈ ({A,B} : Finset (Finset E))) : f H ∉ offEvent R S := by
      obtain ⟨i,hi,hi'⟩ := hit H hh S hs
      exact fun off => (spec H hh i).mp (off i hi) hi'
    exact fun m => m.elim (avoid A (by simp)) (avoid B (by simp))
  exact (not_lt_of_ge (core_bridge G R h e _ f good inj half))
    (core_two_four R A B hA hB tA tB old new _ (Set.Subset.rfl))

/-- Every nonconstant cut of a connected graph has a crossing edge. -/
theorem crossing (H : SimpleGraph (Fin n)) (c : H.Connected) (p : Fin n → Bool)
    (sides : ∃ x y, p x ≠ p y) : ∃ x y, H.Adj x y ∧ p x ≠ p y := by
  by_contra hn
  have mono {x y : Fin n} (w : H.Walk x y) : p x = p y := by
    induction w with
    | nil => rfl
    | cons a _ ih => exact (not_not.mp (fun h => hn ⟨_,_,a,h⟩)).trans ih
  obtain ⟨x,y,ne⟩ := sides
  obtain ⟨w⟩ := c x y
  exact ne (mono w)

/-- Cut certificate: assign each paired centre to the side of its surviving
    neighbour when only one edge is present. The cut may depend on H. -/
theorem weiss_cut_exclusion (G : SimpleGraph (Fin n)) (R A B : Finset E)
    (h : R.card = 2) (e : Blocks R ≃ G.edgeSet)
    (hA : A.card = 4) (hB : B.card = 4)
    (tA : (A ∩ R).card ≤ 1) (tB : (B ∩ R).card ≤ 1)
    (old : ((A ∩ B) \ R).card ≤ 1) (new : (A ∩ B ∩ R).card ≤ 1)
    (pairs : ∀ i ∈ R, ∃ x, ∀ y, G.Adj x y → ∃ j, (e ⟨i,j⟩).val = s(x,y))
    (cuts : ∀ S ∈ ({A,B} : Finset (Finset E)), ∀ H ≤ G, ∃ p : Fin n → Bool,
      (∃ x y, p x ≠ p y) ∧ ∀ x y, H.Adj x y → p x ≠ p y →
        ∃ i ∈ S, ∀ j, (e ⟨i,j⟩).val ∈ H.edgeSet) : ¬ weissHalf G := by
  apply weiss_block_exclusion G R A B h e hA hB tA tB old new
  · intro H hh i hi
    obtain ⟨x,hx⟩ := pairs i hi
    obtain ⟨p,ne,_⟩ := cuts A (by simp) H hh.1
    obtain ⟨a,b,hab⟩ := ne
    have : Nontrivial (Fin n) := ⟨⟨a,b,fun eq => hab (congrArg p eq)⟩⟩
    obtain ⟨y,hy⟩ := hh.2.preconnected.exists_adj_of_nontrivial x
    obtain ⟨j,ej⟩ := hx y (hh.1 hy)
    exact ⟨j,ej ▸ (mem_edgeSet H).mpr hy⟩
  · intro H hh S hs
    obtain ⟨p,ne,c⟩ := cuts S hs H hh.1
    obtain ⟨x,y,adj,diff⟩ := crossing H hh.2 p ne
    exact c x y adj diff

/-- Extend a coloring from the old vertices by making a centre true exactly
    when it has a surviving edge to a true vertex. -/
theorem lift_cut (G H : SimpleGraph (Fin n)) (h : H ≤ G) (V : Finset (Fin n))
    (p : Fin n → Bool) (sides : ∃ x y, x ∉ V ∧ y ∉ V ∧ p x ≠ p y)
    (indep : ∀ x y, G.Adj x y → x ∈ V → y ∉ V)
    (Q : Prop)
    (single : ∀ x y, H.Adj x y → x ∉ V → y ∉ V → p x ≠ p y → Q)
    (double : ∀ x y z, H.Adj x y → H.Adj x z → x ∈ V → p y ≠ p z → Q) :
    ∃ q : Fin n → Bool, (∃ x y, q x ≠ q y) ∧ ∀ x y, H.Adj x y → q x ≠ q y → Q := by
  classical
  let q := fun x => if x ∈ V then decide (∃ y, H.Adj x y ∧ p y = true) else p x
  obtain ⟨a,b,ha,hb,ne⟩ := sides
  refine ⟨q,⟨a,b,by simpa [q,ha,hb] using ne⟩,?_⟩
  have cross (x y : Fin n) (adj : H.Adj x y) (hx : x ∈ V) (diff : q x ≠ q y) : Q := by
    have hy := indep x y (h adj) hx
    simp only [q,hx,hy,ite_true,ite_false] at diff
    cases eq : p y with
    | true =>
      have hit : ∃ z, H.Adj x z ∧ p z = true := ⟨y,adj,eq⟩
      exact (diff ((decide_eq_true hit).trans eq.symm)).elim
    | false =>
      have hit : ∃ z, H.Adj x z ∧ p z = true := by
        by_contra bad
        exact diff ((decide_eq_false bad).trans eq.symm)
      obtain ⟨z,hz,hz'⟩ := hit
      exact double x y z adj hz hx (by simp [eq,hz'])
  intro x y adj diff
  by_cases hx : x ∈ V
  · exact cross x y adj hx diff
  by_cases hy : y ∈ V
  · exact cross y x adj.symm hy diff.symm
  exact single x y adj hx hy (by simpa [q,hx,hy] using diff)

/-- The crossing blocks of a coloring, given by their original endpoints.
    The paired hypothesis records exactly the two edges incident to a centre. -/
theorem weiss_two_colorings_exclusion (G : SimpleGraph (Fin n)) (R A B : Finset E)
    (V : Finset (Fin n)) (h : R.card = 2) (e : Blocks R ≃ G.edgeSet)
    (hA : A.card = 4) (hB : B.card = 4)
    (tA : (A ∩ R).card ≤ 1) (tB : (B ∩ R).card ≤ 1)
    (old : ((A ∩ B) \ R).card ≤ 1) (new : (A ∩ B ∩ R).card ≤ 1)
    (pairs : ∀ i ∈ R, ∃ x, ∀ y, G.Adj x y → ∃ j, (e ⟨i,j⟩).val = s(x,y))
    (indep : ∀ x y, G.Adj x y → x ∈ V → y ∉ V)
    (color : ∀ S ∈ ({A,B} : Finset (Finset E)), ∃ p : Fin n → Bool,
      (∃ x y, x ∉ V ∧ y ∉ V ∧ p x ≠ p y) ∧
      (∀ x y, G.Adj x y → x ∉ V → y ∉ V → p x ≠ p y →
        ∃ i ∈ S, ∀ j, (e ⟨i,j⟩).val = s(x,y)) ∧
      (∀ x y z, G.Adj x y → G.Adj x z → x ∈ V → p y ≠ p z →
        ∃ i ∈ S, ∀ j, (e ⟨i,j⟩).val = s(x,y) ∨ (e ⟨i,j⟩).val = s(x,z))) : ¬ weissHalf G := by
  apply weiss_cut_exclusion G R A B h e hA hB tA tB old new pairs
  intro S hs H hHG
  obtain ⟨p,sides,sg,dg⟩ := color S hs
  apply lift_cut G H hHG V p sides indep
  · intro x y adj hx hy diff
    obtain ⟨i,hi,ji⟩ := sg x y (hHG adj) hx hy diff
    exact ⟨i,hi,fun j => ji j ▸ (mem_edgeSet H).mpr adj⟩
  · intro x y z a b hx diff
    obtain ⟨i,hi,ji⟩ := dg x y z (hHG a) (hHG b) hx diff
    refine ⟨i,hi,fun j => ?_⟩
    rcases ji j with l|r
    · exact l ▸ (mem_edgeSet H).mpr a
    · exact r ▸ (mem_edgeSet H).mpr b
