import EdgeGrouping
import BridgeBound

open scoped Classical

open SimpleGraph

namespace WeissAdjacent

theorem strict_complement {n : ℕ} (G : SimpleGraph (Fin n))
    (opposite : ∀ H ≤ G, H.Connected → ¬ (G \ H).Connected)
    (K : SimpleGraph (Fin n)) (hK : K ≤ G) (noK : ¬ K.Connected)
    (noOther : ¬ (G \ K).Connected) :
    2 * (weissConnectedSpanning G).ncard < (weissSpanning G).ncard := by
  classical
  let C := weissConnectedSpanning G
  let S := weissSpanning G
  let D := S \ C
  let f := fun H : SimpleGraph (Fin n) => G \ H
  have hf {H : SimpleGraph (Fin n)} (h : H ≤ G) : f (f H) = H := by
    change G \ (G \ H) = H
    rw [sdiff_sdiff_right_self, inf_of_le_right h]
  have hCS : C ⊆ S := fun _ h => h.1
  have strict : f '' C ⊂ D := by
    apply lt_of_le_not_ge
    · rintro _ ⟨H,hH,rfl⟩
      exact ⟨show G \ H ≤ G from sdiff_le, fun hp => opposite H hH.1 hH.2 hp.2⟩
    · intro rev
      obtain ⟨H,hH,eq⟩ := rev (show K ∈ D from ⟨hK, fun h => noK h.2⟩)
      exact noOther (show (f K).Connected from by rw [← eq, hf hH.1]; exact hH.2)
  have hinj : Set.InjOn f C := by
    intro H hH J hJ eq
    calc
      H = f (f H) := (hf hH.1).symm
      _ = f (f J) := congrArg f eq
      _ = J := hf hJ.1
  have hs : S = C ∪ D := by
    ext H
    change H ∈ S ↔ H ∈ C ∪ (S \ C)
    exact ⟨fun h => by by_cases hc : H ∈ C <;> simp [hc,h],
      fun h => h.elim (fun hc => hCS hc) (fun hd => hd.1)⟩
  have hsum : S.ncard = C.ncard + D.ncard := by
    rw [hs, Set.ncard_union_eq Set.disjoint_sdiff_right]
  have hlt := Set.ncard_lt_ncard strict
  rw [hinj.ncard_image] at hlt
  change 2 * C.ncard < S.ncard
  omega

theorem two_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (huv : G.Adj u v) (d : G.degree u = 2) :
    ∃ a, a ≠ v ∧ G.Adj u a ∧ ∀ x, G.Adj u x → x = v ∨ x = a := by
  classical
  have hc : (G.neighborFinset u).card = 2 := by rw [card_neighborFinset_eq_degree,d]
  have hv : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv
  have hlt : ({v} : Finset (Fin n)).card < (G.neighborFinset u).card := by simp [hc]
  obtain ⟨a,ha,hav⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have ne : a ≠ v := by simpa using hav
  have sub : ({v,a} : Finset (Fin n)) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv
    · exact ha
  have eq := Finset.eq_of_subset_of_card_le sub (by simp [hc,Ne.symm ne])
  refine ⟨a,ne,(mem_neighborFinset G u a).mp ha,?_⟩
  intro x hx
  have hm := (mem_neighborFinset G u x).mpr hx
  rw [← eq] at hm
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hm

theorem adj_of_connected {n : ℕ} {H : SimpleGraph (Fin n)} (h : H.Connected)
    {u v : Fin n} (ne : u ≠ v) : ∃ x, H.Adj u x := by
  obtain ⟨p⟩ := h u v
  cases p with
  | nil => exact (ne rfl).elim
  | cons ha _ => exact ⟨_,ha⟩

theorem walk_closed {n : ℕ} {H : SimpleGraph (Fin n)} {P : Fin n → Prop}
    (step : ∀ x y, H.Adj x y → P x → P y) {x y : Fin n} (w : H.Walk x y) : P x → P y := by
  induction w with
  | nil => exact id
  | cons adj _ ih => exact fun hx => ih (step _ _ adj hx)

theorem adjacent_strict {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    {u v : Fin n} (uv : G.Adj u v) (du : G.degree u = 2) (dv : G.degree v = 2) :
    2 * (weissConnectedSpanning G).ncard < (weissSpanning G).ncard := by
  classical
  obtain ⟨a,ane,ua,onlyU⟩ := two_neighbors uv du
  obtain ⟨b,bne,vb,onlyV⟩ := two_neighbors uv.symm dv
  have hlt : ({u,v,a} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    calc
      _ ≤ ({v,a} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by have := Finset.card_le_two (a := v) (b := a); omega
      _ < n := by omega
  obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hws : w ≠ u ∧ w ≠ v ∧ w ≠ a := by simpa using hw
  have pair (H : SimpleGraph (Fin n)) (hle : H ≤ G) (h : H.Connected)
      (hc : (G \ H).Connected) (edgeH : H.Adj u v) : False := by
    obtain ⟨x,hx⟩ := adj_of_connected hc uv.ne
    obtain ⟨y,hy⟩ := adj_of_connected hc uv.ne.symm
    have xeq : x = a := (onlyU x ((sdiff_adj _ _ _ _).mp hx).1).resolve_left
      (fun e => ((sdiff_adj _ _ _ _).mp hx).2 (e ▸ edgeH))
    have yeq : y = b := (onlyV y ((sdiff_adj _ _ _ _).mp hy).1).resolve_left
      (fun e => ((sdiff_adj _ _ _ _).mp hy).2 (e ▸ edgeH.symm))
    have noA : ¬ H.Adj u a := xeq ▸ ((sdiff_adj _ _ _ _).mp hx).2
    have noB : ¬ H.Adj v b := yeq ▸ ((sdiff_adj _ _ _ _).mp hy).2
    have step (i j : Fin n) (ij : H.Adj i j) (hi : i = u ∨ i = v) : j = u ∨ j = v := by
      rcases hi with rfl | rfl
      · exact .inr ((onlyU j (hle ij)).resolve_right (fun e => noA (e ▸ ij)))
      · exact .inl ((onlyV j (hle ij)).resolve_right (fun e => noB (e ▸ ij)))
    obtain ⟨p⟩ := h u w
    exact (walk_closed step p (.inl rfl)).elim hws.1 hws.2.1
  have oppose (H : SimpleGraph (Fin n)) (hle : H ≤ G) (h : H.Connected) :
      ¬ (G \ H).Connected := by
    intro hc
    by_cases eh : H.Adj u v
    · exact pair H hle h hc eh
    · apply pair (G \ H) sdiff_le hc
      · rwa [sdiff_sdiff_right_self,inf_of_le_right hle]
      · exact (sdiff_adj _ _ _ _).mpr ⟨uv,eh⟩
  let K := edge u v ⊔ edge u a
  have edge_le {i j : Fin n} (ij : G.Adj i j) : edge i j ≤ G := by
    intro x y xy
    rcases (edge_adj i j x y).mp xy |>.1 with e | e
    · simpa [e.1,e.2] using ij
    · simpa [e.1,e.2] using ij.symm
  have hK : K ≤ G := sup_le (edge_le uv) (edge_le ua)
  have notK : ¬ K.Connected := by
    intro h
    obtain ⟨x,hx⟩ := adj_of_connected h hws.1
    rcases (sup_adj _ _ _ _).mp hx with hv | ha
    · exact ((edge_adj u v w x).mp hv).1.elim (fun e => hws.1 e.1) (fun e => hws.2.1 e.1)
    · exact ((edge_adj u a w x).mp ha).1.elim (fun e => hws.1 e.1) (fun e => hws.2.2 e.1)
  have notComp : ¬ (G \ K).Connected := by
    intro h
    obtain ⟨x,hx⟩ := adj_of_connected h uv.ne
    have bad := ((sdiff_adj _ _ _ _).mp hx).2
    rcases onlyU x ((sdiff_adj _ _ _ _).mp hx).1 with rfl | rfl
    · exact bad ((sup_adj _ _ _ _).mpr (.inl ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,uv.ne⟩)))
    · exact bad ((sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,ua.ne⟩)))
  exact strict_complement G oppose K hK notK notComp

theorem half_no_adjacent_degree_two {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (half : weissHalf G) {u v : Fin n} (du : G.degree u = 2) (dv : G.degree v = 2) :
    ¬ G.Adj u v := fun uv => (adjacent_strict hn G uv du dv).ne half

theorem half_two_degree_two_at_most_one_four {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) (half : weissHalf G) {u v : Fin n}
    (ne : u ≠ v) (du : G.degree u = 2) (dv : G.degree v = 2) :
    ((Finset.univ : Finset (Fin n)).filter (fun x => G.degree x = 4)).card ≤ 1 := by
  classical
  let V : Finset (Fin n) := {u,v}
  have hdeg (x : Fin n) (hx : x ∈ V) : G.degree x = 2 := by
    rcases (show x = u ∨ x = v by simpa [V] using hx) with rfl | rfl
    · exact du
    · exact dv
  exact WeissGrouping.at_most_one_four G V hdeg
    (fun x y adj hx hy => half_no_adjacent_degree_two hn G half (hdeg x hx) (hdeg y hy) adj)
    (by simp [V,ne]) half

end WeissAdjacent
