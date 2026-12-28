import Target

open SimpleGraph

namespace WeissVertexExtension

variable {V : Type*}

def rel (G : SimpleGraph V) (S : Set V) : Option V → Option V → Prop
  | some x, some y => G.Adj x y
  | none, some y => y ∈ S
  | some _, none => False
  | none, none => False

def addVertex (G : SimpleGraph V) (S : Set V) : SimpleGraph (Option V) :=
  fromRel (rel G S)

theorem old_edge (G : SimpleGraph V) (S : Set V) (x y : V) :
    (addVertex G S).Adj (some x) (some y) ↔ G.Adj x y := by
  unfold addVertex
  rw [fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact (show G.Adj y x from h).symm
  · exact fun h => ⟨fun e => h.ne (Option.some.inj e), .inl h⟩

theorem new_edge (G : SimpleGraph V) (S : Set V) (x : V) :
    (addVertex G S).Adj none (some x) ↔ x ∈ S := by
  simp [addVertex, fromRel_adj, rel]

def covered (G : SimpleGraph V) (S : Set V) : Option V → Prop
  | none => True
  | some x => ∃ y ∈ S, G.Reachable x y

theorem covered_step (G : SimpleGraph V) (S : Set V) {x y : Option V}
    (h : (addVertex G S).Adj x y) : covered G S x → covered G S y := by
  cases y with
  | none => exact fun _ => trivial
  | some y =>
    cases x with
    | none => exact fun _ => ⟨y,(new_edge G S y).mp h,.rfl⟩
    | some x =>
      rintro ⟨z,hz,p⟩
      exact ⟨z,hz,(((old_edge G S x y).mp h).symm.reachable).trans p⟩

theorem walk_covers (G : SimpleGraph V) (S : Set V) {x y : Option V}
    (p : (addVertex G S).Walk x y) : covered G S x → covered G S y := by
  induction p with
  | nil => exact id
  | cons adj _ ih => exact fun hx => ih (covered_step G S adj hx)

/-- The new vertex connects the graph exactly when its retained neighbors meet
    every component of the old graph. -/
theorem connected_iff_hits_components (G : SimpleGraph V) (S : Set V) :
    (addVertex G S).Connected ↔ ∀ x, ∃ y ∈ S, G.Reachable x y := by
  constructor
  · intro h x
    obtain ⟨p⟩ := h none (some x)
    exact walk_covers G S p trivial
  · intro hit
    let i : G →g addVertex G S := ⟨some, fun {_ _} h => (old_edge _ _ _ _).mpr h⟩
    have reach (x : Option V) : (addVertex G S).Reachable none x := by
      cases x with
      | none => exact .rfl
      | some x =>
        obtain ⟨y,hy,p⟩ := hit x
        exact ((new_edge G S y).mpr hy).reachable.trans (p.symm.map i)
    exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

def fiber (G : SimpleGraph V) (S : Set V) (c : G.ConnectedComponent) : Set V :=
  {x | x ∈ S ∧ G.connectedComponentMk x = c}

theorem connected_iff_nonempty_fibers (G : SimpleGraph V) (S : Set V) :
    (addVertex G S).Connected ↔ ∀ c, (fiber G S c).Nonempty := by
  rw [connected_iff_hits_components]
  constructor
  · intro hit c
    induction c using ConnectedComponent.ind with
    | h x =>
      obtain ⟨y,hy,hr⟩ := hit x
      exact ⟨y,hy,(ConnectedComponent.eq.mpr hr).symm⟩
  · intro hit x
    obtain ⟨y,hy,he⟩ := hit (G.connectedComponentMk x)
    exact ⟨y,hy,ConnectedComponent.eq.mp he.symm⟩

def sectionChoices (G : SimpleGraph V) (S : Set V) (c : G.ConnectedComponent) :
    Set (Set V) := {T | T ⊆ fiber G S c ∧ T.Nonempty}

def extensionChoices (G : SimpleGraph V) (S : Set V) : Set (Set V) :=
  {T | T ⊆ S ∧ (addVertex G T).Connected}

def extensionEquiv (G : SimpleGraph V) (S : Set V) :
    extensionChoices G S ≃ ((c : G.ConnectedComponent) → sectionChoices G S c) where
  toFun T c := ⟨fiber G T.1 c, fun _ h => ⟨T.2.1 h.1,h.2⟩,
    (connected_iff_nonempty_fibers G T.1).mp T.2.2 c⟩
  invFun f := ⟨{x | x ∈ (f (G.connectedComponentMk x)).1},
    fun x hx => ((f (G.connectedComponentMk x)).2.1 hx).1, by
      apply (connected_iff_nonempty_fibers G _).mpr
      intro c
      obtain ⟨x,hx⟩ := (f c).2.2
      have he := ((f c).2.1 hx).2
      refine ⟨x, ?_, he⟩
      change x ∈ (f (G.connectedComponentMk x)).1
      rwa [he]⟩
  left_inv T := by
    apply Subtype.ext
    ext x
    change (x ∈ T.1 ∧ G.connectedComponentMk x = G.connectedComponentMk x) ↔ x ∈ T.1
    simp
  right_inv f := by
    funext c
    apply Subtype.ext
    ext x
    change (x ∈ (f (G.connectedComponentMk x)).1 ∧ G.connectedComponentMk x = c) ↔ x ∈ (f c).1
    constructor
    · rintro ⟨hx,he⟩
      rwa [he] at hx
    · intro hx
      have he := ((f c).2.1 hx).2
      exact ⟨by rwa [he],he⟩

theorem sectionChoices_card [Finite V] (G : SimpleGraph V) (S : Set V)
    (c : G.ConnectedComponent) :
    (sectionChoices G S c).ncard = 2 ^ (fiber G S c).ncard - 1 := by
  have he : sectionChoices G S c = 𝒫 (fiber G S c) \ {∅} := by
    ext T
    change (T ⊆ fiber G S c ∧ T.Nonempty) ↔ (T ⊆ fiber G S c ∧ T ∉ ({∅} : Set (Set V)))
    rw [Set.mem_singleton_iff, Set.nonempty_iff_ne_empty]
  rw [he, Set.ncard_sdiff, Set.ncard_powerset, Set.ncard_singleton]
  exact Set.singleton_subset_iff.mpr (Set.empty_subset _)

open scoped BigOperators in
theorem extensionChoices_card [Finite V] (G : SimpleGraph V) (S : Set V)
    [Fintype G.ConnectedComponent] :
    (extensionChoices G S).ncard = ∏ c : G.ConnectedComponent, (2 ^ (fiber G S c).ncard - 1) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (extensionEquiv G S), Nat.card_pi]
  simp only [Nat.card_coe_set_eq, sectionChoices_card]

def oldPart (H : SimpleGraph (Option V)) : SimpleGraph V := H.comap some

def newNeighbors (H : SimpleGraph (Option V)) : Set V := {v | H.Adj none (some v)}

theorem oldPart_addVertex (G : SimpleGraph V) (S : Set V) :
    oldPart (addVertex G S) = G := by
  ext x y
  exact old_edge G S x y

theorem newNeighbors_addVertex (G : SimpleGraph V) (S : Set V) :
    newNeighbors (addVertex G S) = S := by
  ext x
  exact new_edge G S x

theorem addVertex_parts (H : SimpleGraph (Option V)) :
    addVertex (oldPart H) (newNeighbors H) = H := by
  ext x y
  cases x with
  | none =>
    cases y with
    | none => simp
    | some y => exact new_edge _ _ y
  | some x =>
    cases y with
    | none => rw [adj_comm, new_edge]; exact H.adj_comm none (some x)
    | some y => exact old_edge _ _ x y

theorem addVertex_le {G H : SimpleGraph V} {S T : Set V} (hle : H ≤ G) (hst : T ⊆ S) :
    addVertex H T ≤ addVertex G S := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => exact (h.ne rfl).elim
    | some y => exact (new_edge G S y).mpr (hst ((new_edge H T y).mp h))
  | some x =>
    cases y with
    | none => exact ((new_edge G S x).mpr (hst ((new_edge H T x).mp h.symm))).symm
    | some y => exact (old_edge G S x y).mpr (hle ((old_edge H T x y).mp h))

def spanningExtensionEquiv (G : SimpleGraph V) (S : Set V) :
    {H : SimpleGraph (Option V) | H ≤ addVertex G S ∧ H.Connected} ≃
      ((F : {F : SimpleGraph V | F ≤ G}) × extensionChoices F.1 S) where
  toFun H := ⟨⟨oldPart H.1, fun x y h => (old_edge G S x y).mp (H.2.1 h)⟩,
    ⟨newNeighbors H.1, fun x hx => (new_edge G S x).mp (H.2.1 hx),
    (addVertex_parts H.1).symm ▸ H.2.2⟩⟩
  invFun F := ⟨addVertex F.1.1 F.2.1, addVertex_le F.1.2 F.2.2.1, F.2.2.2⟩
  left_inv H := Subtype.ext (addVertex_parts H.1)
  right_inv F := by
    rcases F with ⟨⟨F,hF⟩,⟨T,hT⟩⟩
    apply Sigma.ext
    · exact Subtype.ext (oldPart_addVertex F T)
    · change HEq (⟨newNeighbors (addVertex F T), _⟩ :
        extensionChoices (oldPart (addVertex F T)) S) (⟨T,hT⟩ : extensionChoices F S)
      apply (Subtype.heq_iff_coe_eq (fun U => by rw [oldPart_addVertex])).mpr
      exact newNeighbors_addVertex F T

open scoped BigOperators in
noncomputable def extensionWeight [Finite V] (G : SimpleGraph V) (S : Set V) : ℕ := by
  letI : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk
    (fun c => by induction c using ConnectedComponent.ind with | h x => exact ⟨x,rfl⟩)
  letI := Fintype.ofFinite G.ConnectedComponent
  exact ∏ c : G.ConnectedComponent, (2 ^ (fiber G S c).ncard - 1)

theorem extensionWeight_eq [Finite V] (F : SimpleGraph V) (S : Set V) :
    (extensionChoices F S).ncard = extensionWeight F S := by
  let _ : Finite F.ConnectedComponent := Finite.of_surjective F.connectedComponentMk
    (fun c => by induction c using ConnectedComponent.ind with | h x => exact ⟨x,rfl⟩)
  let _ := Fintype.ofFinite F.ConnectedComponent
  exact extensionChoices_card F S

open scoped BigOperators in
theorem spanningExtension_card [Finite V] (G : SimpleGraph V) (S : Set V)
    [Fintype {F : SimpleGraph V | F ≤ G}] :
    {H : SimpleGraph (Option V) | H ≤ addVertex G S ∧ H.Connected}.ncard =
      ∑ F : {F : SimpleGraph V | F ≤ G}, extensionWeight F.1 S := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (spanningExtensionEquiv G S), Nat.card_sigma]
  simp only [Nat.card_coe_set_eq, extensionWeight_eq]

end WeissVertexExtension
