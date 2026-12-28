import CoreBridge

open SimpleGraph
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- Each neighbour of an old vertex labels the block carrying its edge.
    A centre has exactly two neighbours, and a block at that centre covers both. -/
theorem vertex_cut_data (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (V : Finset (Fin n))
    (R : Finset E) (e : Blocks R ≃ G.edgeSet) (v : Fin n) (hv : v ∉ V)
    (w : Fin n) (hw : w ∉ V) (ne : v ≠ w)
    (idx : Fin n → E) (inj : Set.InjOn idx (G.neighborSet v))
    (old : ∀ y, G.Adj v y → y ∉ V → ∀ j, (e ⟨idx y,j⟩).val = s(v,y))
    (pair : ∀ y, G.Adj v y → y ∈ V → ∀ z, G.Adj y z → z ≠ v →
      ∀ j, (e ⟨idx y,j⟩).val = s(y,v) ∨ (e ⟨idx y,j⟩).val = s(y,z)) :
    let S := (G.neighborFinset v).image idx
    S.card = G.degree v ∧ ∃ p : Fin n → Bool,
      (∃ x y, x ∉ V ∧ y ∉ V ∧ p x ≠ p y) ∧
      (∀ x y, G.Adj x y → x ∉ V → y ∉ V → p x ≠ p y →
        ∃ i ∈ S, ∀ j, (e ⟨i,j⟩).val = s(x,y)) ∧
      (∀ x y z, G.Adj x y → G.Adj x z → x ∈ V → p y ≠ p z →
        ∃ i ∈ S, ∀ j, (e ⟨i,j⟩).val = s(x,y) ∨ (e ⟨i,j⟩).val = s(x,z)) := by
  dsimp only
  constructor
  · rw [Finset.card_image_iff.mpr, card_neighborFinset_eq_degree]
    exact fun a ha b hb => inj ((G.mem_neighborFinset v a).mp ha) ((G.mem_neighborFinset v b).mp hb)
  let p := fun x => decide (x = v)
  have diff (x y : Fin n) (h : p x ≠ p y) : x = v ∧ y ≠ v ∨ y = v ∧ x ≠ v := by
    by_cases a : x = v <;> by_cases b : y = v <;> simp_all [p]
  have mem (y : Fin n) (hy : G.Adj v y) : idx y ∈ (G.neighborFinset v).image idx :=
    Finset.mem_image.mpr ⟨y,(G.mem_neighborFinset v y).mpr hy,rfl⟩
  refine ⟨p,⟨v,w,hv,hw,by simp [p,ne.symm]⟩,?_,?_⟩
  · intro x y adj hx hy d
    rcases diff x y d with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨_,mem y adj,old y adj hy⟩
    · exact ⟨_,mem x adj.symm,fun j => (old x adj.symm hx j).trans Sym2.eq_swap⟩
  · intro x y z a b hx d
    rcases diff y z d with ⟨rfl,hn⟩|⟨rfl,hn⟩
    · exact ⟨_,mem x a.symm,pair x a.symm hx z b hn⟩
    · exact ⟨_,mem x b.symm,fun j => (pair x b.symm hx y a hn j).symm⟩

omit [Fintype E] in
/-- Two old vertices can share at most one ordinary block: their mutual edge. -/
theorem vertex_old_overlap (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Finset E) (e : Blocks R ≃ G.edgeSet) (u v : Fin n) (ne : u ≠ v)
    (f g : Fin n → E)
    (sf : ∀ y, G.Adj u y → ∀ j, f y ∉ R → (e ⟨f y,j⟩).val = s(u,y))
    (sg : ∀ y, G.Adj v y → ∀ j, g y ∉ R → (e ⟨g y,j⟩).val = s(v,y)) :
    (((G.neighborFinset u).image f ∩ (G.neighborFinset v).image g) \ R).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have read (i : E) (hi : i ∈ ((G.neighborFinset u).image f ∩ (G.neighborFinset v).image g) \ R) :
      ∃ j : slots R i, (e ⟨i,j⟩).val = s(u,v) := by
    have ⟨hab,hr⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hab
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hb
    let j : slots R (f a) := ⟨0,by simp [hr]⟩
    have h1 := sf a ((G.mem_neighborFinset u a).mp ha') j hr
    have hr' : g b ∉ R := eb ▸ hr
    have h2 := sg b ((G.mem_neighborFinset v b).mp hb) (⟨0,by simp [hr']⟩ : slots R (g b)) hr'
    have he : (e (⟨g b,⟨0,by simp [hr']⟩⟩ : Blocks R)).val = (e ⟨f a,j⟩).val := by
      apply congrArg (fun x : Blocks R => (e x).val)
      refine Sigma.ext eb ?_
      generalize g b = i at eb hr' ⊢
      subst i
      rfl
    rcases Sym2.eq_iff.mp (h1.symm.trans (he.symm.trans h2)) with hh|hh
    · exact (ne hh.1).elim
    · exact ⟨j,hh.2 ▸ h1⟩
  intro i hi k hk
  obtain ⟨a,ha⟩ := read i hi
  obtain ⟨b,hb⟩ := read k hk
  exact congrArg Sigma.fst (e.injective (Subtype.ext (ha.trans hb.symm)))

omit [Fintype E] in
theorem vertex_replacement_count (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (R : Finset E) (v : Fin n) (f : Fin n → E)
    (kind : ∀ y, G.Adj v y → (f y ∈ R ↔ y ∈ V))
    (bound : (G.neighborFinset v ∩ V).card ≤ 1) :
    ((G.neighborFinset v).image f ∩ R).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).1
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hb).1
  have hx' := (kind x ((G.mem_neighborFinset v x).mp hx)).mp (Finset.mem_inter.mp ha).2
  have hy' := (kind y ((G.mem_neighborFinset v y).mp hy)).mp (Finset.mem_inter.mp hb).2
  exact congrArg f (Finset.card_le_one.mp bound _ (Finset.mem_inter.mpr ⟨hx,hx'⟩)
    _ (Finset.mem_inter.mpr ⟨hy,hy'⟩))

/-- Common indexing interface for the two four-valent vertices. -/
theorem weiss_four_vertices (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (R : Finset E) (e : Blocks R ≃ G.edgeSet)
    (h : R.card = 2) (u v : Fin n) (ne : u ≠ v)
    (hu : u ∉ V) (hv : v ∉ V) (du : G.degree u = 4) (dv : G.degree v = 4)
    (bu : (G.neighborFinset u ∩ V).card ≤ 1) (bv : (G.neighborFinset v ∩ V).card ≤ 1)
    (indep : ∀ x y, G.Adj x y → x ∈ V → y ∉ V)
    (pairs : ∀ i ∈ R, ∃ x, ∀ y, G.Adj x y → ∃ j, (e ⟨i,j⟩).val = s(x,y))
    (idx : Fin n → Fin n → E)
    (inj : ∀ x, x ∉ V → Set.InjOn (idx x) (G.neighborSet x))
    (kind : ∀ x, x ∉ V → ∀ y, G.Adj x y → (idx x y ∈ R ↔ y ∈ V))
    (old : ∀ x, x ∉ V → ∀ y, G.Adj x y → y ∉ V → ∀ j, (e ⟨idx x y,j⟩).val = s(x,y))
    (pair : ∀ x, x ∉ V → ∀ y, G.Adj x y → y ∈ V → ∀ z, G.Adj y z → z ≠ x →
      ∀ j, (e ⟨idx x y,j⟩).val = s(y,x) ∨ (e ⟨idx x y,j⟩).val = s(y,z)) : ¬ weissHalf G := by
  let A := (G.neighborFinset u).image (idx u)
  let B := (G.neighborFinset v).image (idx v)
  have a := vertex_cut_data G V R e u hu v hv ne (idx u) (inj u hu) (old u hu) (pair u hu)
  have b := vertex_cut_data G V R e v hv u hu ne.symm (idx v) (inj v hv) (old v hv) (pair v hv)
  have ta := vertex_replacement_count G V R u (idx u) (kind u hu) bu
  have tb := vertex_replacement_count G V R v (idx v) (kind v hv) bv
  have shared := vertex_old_overlap G R e u v ne (idx u) (idx v)
    (fun y adj j hn => old u hu y adj (fun m => hn ((kind u hu y adj).mpr m)) j)
    (fun y adj j hn => old v hv y adj (fun m => hn ((kind v hv y adj).mpr m)) j)
  have sh : (A ∩ B ∩ R).card ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) ta
    exact fun _ m => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp m).1).1,
      (Finset.mem_inter.mp m).2⟩
  apply weiss_two_colorings_exclusion G R A B V h e (a.1.trans du) (b.1.trans dv)
    ta tb shared sh pairs indep
  intro S hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl
  · exact a.2
  · exact b.2
