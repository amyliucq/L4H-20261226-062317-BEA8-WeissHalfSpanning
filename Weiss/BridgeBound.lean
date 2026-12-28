import Target
import Mathlib.Combinatorics.SimpleGraph.Operations

open SimpleGraph

/-- Relative edge complement pairs each connected spanning graph with a
    disconnected one when every connected spanning graph contains an edge e.
    A disconnected graph containing e witnesses strictness. -/
theorem weiss_strict_of_mandatory_edge {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n))
    (mandatory : ∀ H ∈ weissConnectedSpanning G, e ∈ H.edgeSet)
    (K : SimpleGraph (Fin n)) (hKG : K ≤ G) (heK : e ∈ K.edgeSet)
    (hK : ¬ K.Connected) :
    2 * (weissConnectedSpanning G).ncard < (weissSpanning G).ncard := by
  classical
  let C := weissConnectedSpanning G
  let S := weissSpanning G
  let D := S \ C
  let f := fun H : SimpleGraph (Fin n) => G \ H
  have hCS : C ⊆ S := fun _ h => h.1
  have hno (H : SimpleGraph (Fin n)) (hH : H ∈ C) : e ∉ (f H).edgeSet := by
    intro h
    change e ∈ (G \ H).edgeSet at h
    rw [edgeSet_sdiff] at h
    exact h.2 (mandatory H hH)
  have hmap : f '' C ⊆ D := by
    rintro _ ⟨H,hH,rfl⟩
    have hle : f H ≤ G := sdiff_le
    exact ⟨hle, fun hc => hno H hH (mandatory _ hc)⟩
  have hinj : Set.InjOn f C := by
    intro H hH J hJ eq
    have h1 : G \ (G \ H) = H := by rw [sdiff_sdiff_right_self, inf_of_le_right (hCS hH)]
    have h2 : G \ (G \ J) = J := by rw [sdiff_sdiff_right_self, inf_of_le_right (hCS hJ)]
    exact h1.symm.trans ((congrArg (fun X => G \ X) eq).trans h2)
  have strict : f '' C ⊂ D := by
    apply lt_of_le_not_ge hmap
    intro rev
    have hKD : K ∈ D := ⟨hKG, fun h => hK h.2⟩
    obtain ⟨H,hH,rfl⟩ := rev hKD
    exact hno H hH heK
  have hs : S = C ∪ D := by
    ext H
    change H ∈ S ↔ H ∈ C ∪ (S \ C)
    exact ⟨fun h => by by_cases hc : H ∈ C <;> simp [hc,h],
      fun h => h.elim (fun hc => hCS hc) (fun hd => hd.1)⟩
  have hc : (f '' C).ncard = C.ncard := hinj.ncard_image
  have hl := Set.ncard_lt_ncard strict
  have hsum : S.ncard = C.ncard + D.ncard := by
    rw [hs, Set.ncard_union_eq Set.disjoint_sdiff_right]
  change 2 * C.ncard < S.ncard
  omega

/-- A bridge forces strictly fewer than half of the spanning graphs to be
    connected if there exists a third vertex. -/
theorem weiss_bridge_bound {n : ℕ} (G : SimpleGraph (Fin n)) (u v w : Fin n)
    (huv : G.Adj u v) (hG : G.IsBridge s(u,v)) (hwu : w ≠ u) (hwv : w ≠ v) :
    2 * (weissConnectedSpanning G).ncard < (weissSpanning G).ncard := by
  have hm : ∀ H ∈ weissConnectedSpanning G, s(u,v) ∈ H.edgeSet := by
    intro H hh
    by_contra hn
    have hle : H ≤ G.deleteEdges {s(u,v)} := by
      intro a b hab
      have hs : s(a,b) ∈ H.edgeSet := hab
      refine (deleteEdges_adj).2 ⟨hh.1 hab, ?_⟩
      simpa only [Set.mem_singleton_iff] using fun e : s(a,b) = s(u,v) => hn (e ▸ hs)
    exact (isBridge_iff.mp hG) ((hh.2.mono hle) u v)
  let K := edge u v
  have hKG : K ≤ G := by
    intro a b hab
    rcases ((edge_adj u v a b).1 hab).1 with h | h
    · simpa [h.1,h.2] using huv
    · simpa [h.1,h.2] using huv.symm
  have heK : s(u,v) ∈ K.edgeSet := (edge_adj u v u v).2 ⟨Or.inl ⟨rfl,rfl⟩,huv.ne⟩
  have hK : ¬ K.Connected := by
    intro h
    obtain ⟨p⟩ := h w u
    cases p with
    | nil => exact hwu rfl
    | cons ha _ =>
      rcases ((edge_adj u v _ _).1 ha).1 with h' | h'
      · exact hwu h'.1
      · exact hwv h'.1
  exact weiss_strict_of_mandatory_edge G _ hm K hKG heK hK

/-- In the frozen counting model, a half-connected graph of order at least
    three cannot contain a bridge. -/
theorem weiss_half_no_bridge {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hhalf : weissHalf G) {u v : Fin n} (huv : G.Adj u v) :
    ¬ G.IsBridge s(u,v) := by
  classical
  intro hb
  have hcard : ({u,v} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_two (by omega)
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hwu : w ≠ u := fun eq => hw (by simp [eq])
  have hwv : w ≠ v := fun eq => hw (by simp [eq])
  exact (weiss_bridge_bound G u v w huv hb hwu hwv).ne hhalf
