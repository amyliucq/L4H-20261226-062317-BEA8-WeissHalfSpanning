import Target
import Mathlib.Combinatorics.SimpleGraph.Operations

open SimpleGraph

namespace WeissCliqueGrowth

variable {V K : Type*}

def outside (H : SimpleGraph (V ⊕ K)) : SimpleGraph V := H.comap Sum.inl

def boundary (H : SimpleGraph (V ⊕ K)) : Set V :=
  {v | ∃ k : K, H.Adj (.inl v) (.inr k)}

def hits (F : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v, ∃ s ∈ S, F.Reachable v s

private def covered (H : SimpleGraph (V ⊕ K)) : V ⊕ K → Prop
  | .inl v => ∃ s ∈ boundary H, (outside H).Reachable v s
  | .inr _ => True

private theorem step (H : SimpleGraph (V ⊕ K)) {x y : V ⊕ K}
    (h : H.Adj x y) (hx : covered H x) : covered H y := by
  cases y with
  | inr k => trivial
  | inl v =>
    cases x with
    | inr k => exact ⟨v, ⟨k, h.symm⟩, .rfl⟩
    | inl w =>
      obtain ⟨s, hs, hw⟩ := hx
      exact ⟨s, hs, ((show (outside H).Adj v w from h.symm).reachable).trans hw⟩

private theorem walk (H : SimpleGraph (V ⊕ K)) {x y : V ⊕ K}
    (p : H.Walk x y) (hx : covered H x) : covered H y := by
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (step H h hx)

theorem connected_hits [Nonempty K] (H : SimpleGraph (V ⊕ K)) (hH : H.Connected) :
    hits (outside H) (boundary H) := by
  obtain ⟨k⟩ := ‹Nonempty K›
  intro v
  obtain ⟨p⟩ := hH (.inr k) (.inl v)
  exact walk H p trivial

theorem connected_iff_hits [Nonempty K] (H : SimpleGraph (V ⊕ K))
    (hK : (H.comap Sum.inr).Connected) :
    H.Connected ↔ hits (outside H) (boundary H) := by
  refine ⟨connected_hits H, ?_⟩
  intro hh
  obtain ⟨k₀⟩ := ‹Nonempty K›
  let i : (H.comap Sum.inr) →g H := ⟨Sum.inr, fun {_ _} h => h⟩
  let j : outside H →g H := ⟨Sum.inl, fun {_ _} h => h⟩
  have reach (v : V ⊕ K) : H.Reachable (.inr k₀) v := by
    cases v with
    | inr k => exact (hK k₀ k).map i
    | inl v =>
      obtain ⟨s, ⟨k, hk⟩, p⟩ := hh v
      exact ((hK k₀ k).map i).trans (hk.symm.reachable.trans (p.symm.map j))
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

def connectedChoices (G : SimpleGraph (V ⊕ K)) : Set (SimpleGraph (V ⊕ K)) :=
  {H | H ≤ G ∧ H.Connected}

def potentialChoices (G : SimpleGraph (V ⊕ K)) : Set (SimpleGraph (V ⊕ K)) :=
  {H | H ≤ G ∧ hits (outside H) (boundary G)}

theorem connectedChoices_subset [Nonempty K] (G : SimpleGraph (V ⊕ K)) :
    connectedChoices G ⊆ potentialChoices G := by
  intro H h
  refine ⟨h.1, fun v => ?_⟩
  obtain ⟨s, ⟨k, hk⟩, p⟩ := connected_hits H h.2 v
  exact ⟨s, ⟨k, h.1 hk⟩, p⟩

theorem connectedChoices_ssubset [Nonempty K] [Nontrivial (V ⊕ K)]
    (G : SimpleGraph (V ⊕ K)) (hG : hits (outside G) (boundary G)) :
    connectedChoices G ⊂ potentialChoices G := by
  refine lt_of_le_not_ge (connectedChoices_subset G) ?_
  let i : V ↪ V ⊕ K := ⟨Sum.inl, Sum.inl_injective⟩
  let H := (outside G).map i
  have hh : H ∈ potentialChoices G := by
    refine ⟨SimpleGraph.map_comap_le i G, ?_⟩
    have h : outside H = outside G := SimpleGraph.comap_map_eq i _
    rwa [h]
  intro hle
  have hcon := (hle hh).2
  obtain ⟨k⟩ := ‹Nonempty K›
  obtain ⟨a, ha⟩ := exists_ne (Sum.inr k : V ⊕ K)
  have hc : ∀ b, ¬ H.Adj (Sum.inr k) b := by
    intro b hb
    obtain ⟨_, w, _, _, hw, _⟩ := (SimpleGraph.map_adj' i (outside G) _ _).mp hb
    change (Sum.inl w : V ⊕ K) = Sum.inr k at hw
    cases hw
  obtain ⟨p⟩ := hcon (.inr k) a
  cases p with
  | nil => exact ha rfl
  | cons h _ => exact hc _ h

theorem connectedChoices_card_lt [Finite V] [Finite K] [Nonempty K] [Nontrivial (V ⊕ K)]
    (G : SimpleGraph (V ⊕ K)) (hG : hits (outside G) (boundary G)) :
    (connectedChoices G).ncard < (potentialChoices G).ncard := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite K
  let _ : Finite (V ⊕ K) := Finite.of_fintype (α := V ⊕ K)
  exact Set.ncard_lt_ncard (connectedChoices_ssubset G hG) (Set.toFinite _)

def leftEmb : V ↪ V ⊕ K := ⟨Sum.inl, Sum.inl_injective⟩

def frame : SimpleGraph (V ⊕ K) := (⊤ : SimpleGraph V).map leftEmb

def rest (H : SimpleGraph (V ⊕ K)) : SimpleGraph (V ⊕ K) := H \ frame

private theorem frame_left (x y : V) : (frame (K := K)).Adj (.inl x) (.inl y) ↔ x ≠ y := by
  change ((⊤ : SimpleGraph V).map (leftEmb (K := K))).Adj (.inl x) (.inl y) ↔ x ≠ y
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨u, v, huv, hx, hy⟩
    have h₁ : u = x := Sum.inl.inj hx
    have h₂ : v = y := Sum.inl.inj hy
    simpa [h₁,h₂] using huv.ne
  · intro h
    exact ⟨x,y,h,rfl,rfl⟩

private theorem outside_rest (H : SimpleGraph (V ⊕ K)) : outside (rest H) = ⊥ := by
  ext x y
  change (H \ frame).Adj (.inl x) (.inl y) ↔ False
  rw [SimpleGraph.sdiff_adj, frame_left]
  exact ⟨fun h => h.2 (fun eq => h.1.ne (congrArg Sum.inl eq)), False.elim⟩

private theorem map_outside_eq_inf_frame (H : SimpleGraph (V ⊕ K)) :
    (outside H).map leftEmb = H ⊓ frame := by
  ext a b
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    exact ⟨h, (frame_left x y).mpr h.ne⟩
  · rintro ⟨h,hf⟩
    change ((⊤ : SimpleGraph V).map (leftEmb (K := K))).Adj a b at hf
    obtain ⟨x,y,_,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hf
    exact ⟨x,y,h,rfl,rfl⟩

private theorem split_recover (H : SimpleGraph (V ⊕ K)) :
    (outside H).map leftEmb ⊔ rest H = H := by
  classical
  rw [map_outside_eq_inf_frame]
  ext a b
  change (H.Adj a b ∧ frame.Adj a b) ∨ (H.Adj a b ∧ ¬frame.Adj a b) ↔ H.Adj a b
  tauto

private theorem outside_join (F : SimpleGraph V) {R G : SimpleGraph (V ⊕ K)}
    (hR : R ≤ rest G) : outside (F.map leftEmb ⊔ R) = F := by
  have h : outside R = ⊥ := by
    apply bot_unique
    rw [← outside_rest G]
    exact fun _ _ h => hR h
  have hm : outside (F.map (leftEmb (K := K))) = F := SimpleGraph.comap_map_eq leftEmb F
  ext x y
  change (outside (F.map (leftEmb (K := K)))).Adj x y ∨ (outside R).Adj x y ↔ F.Adj x y
  rw [h, hm]
  simp

private theorem rest_join (F : SimpleGraph V) {R G : SimpleGraph (V ⊕ K)}
    (hR : R ≤ rest G) : rest (F.map leftEmb ⊔ R) = R := by
  have hf : F.map (leftEmb (K := K)) ≤ frame := SimpleGraph.map_monotone leftEmb le_top
  ext a b
  change ((F.map (leftEmb (K := K))).Adj a b ∨ R.Adj a b) ∧ ¬frame.Adj a b ↔ R.Adj a b
  refine ⟨fun ⟨h,hn⟩ => h.resolve_left (fun hh => hn (hf hh)), fun h => ⟨.inr h, (hR h).2⟩⟩

def outsideChoices (G : SimpleGraph (V ⊕ K)) : Set (SimpleGraph V) :=
  {F | F ≤ outside G ∧ hits F (boundary G)}

def potentialEquiv (G : SimpleGraph (V ⊕ K)) :
    potentialChoices G ≃ outsideChoices G × {J : SimpleGraph (V ⊕ K) | J ≤ rest G} where
  toFun H := ⟨⟨outside H.1, fun _ _ h => H.2.1 h, H.2.2⟩,
    ⟨rest H.1, fun _ _ h => ⟨H.2.1 h.1, h.2⟩⟩⟩
  invFun p := ⟨p.1.1.map leftEmb ⊔ p.2.1,
    sup_le ((SimpleGraph.map_le_iff_le_comap (f := leftEmb)).mpr p.1.2.1)
      (p.2.2.trans sdiff_le), by
        change hits (outside (p.1.1.map leftEmb ⊔ p.2.1)) (boundary G)
        rw [outside_join p.1.1 p.2.2]
        exact p.1.2.2⟩
  left_inv H := Subtype.ext (split_recover H.1)
  right_inv p := Prod.ext (Subtype.ext (outside_join p.1.1 p.2.2))
    (Subtype.ext (rest_join p.1.1 p.2.2))

theorem potentialChoices_card (G : SimpleGraph (V ⊕ K)) :
    (potentialChoices G).ncard = (outsideChoices G).ncard *
      ({J : SimpleGraph (V ⊕ K) | J ≤ rest G} : Set _).ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (potentialEquiv G), Nat.card_prod,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]

def spanningEquiv (G : SimpleGraph (V ⊕ K)) :
    {H : SimpleGraph (V ⊕ K) | H ≤ G} ≃
      {F : SimpleGraph V | F ≤ outside G} × {J : SimpleGraph (V ⊕ K) | J ≤ rest G} where
  toFun H := ⟨⟨outside H.1, fun _ _ h => H.2 h⟩,
    ⟨rest H.1, fun _ _ h => ⟨H.2 h.1, h.2⟩⟩⟩
  invFun p := ⟨p.1.1.map leftEmb ⊔ p.2.1,
    sup_le ((SimpleGraph.map_le_iff_le_comap (f := leftEmb)).mpr p.1.2)
      (p.2.2.trans sdiff_le)⟩
  left_inv H := Subtype.ext (split_recover H.1)
  right_inv p := Prod.ext (Subtype.ext (outside_join p.1.1 p.2.2))
    (Subtype.ext (rest_join p.1.1 p.2.2))

theorem spanningChoices_card (G : SimpleGraph (V ⊕ K)) :
    ({H : SimpleGraph (V ⊕ K) | H ≤ G} : Set _).ncard =
      ({F : SimpleGraph V | F ≤ outside G} : Set _).ncard *
        ({J : SimpleGraph (V ⊕ K) | J ≤ rest G} : Set _).ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (spanningEquiv G), Nat.card_prod,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]

/-- A half-connected graph requires strictly more than half the outside edge
    subsets to hit the available boundary in every outside component. -/
theorem half_requires_majority [Finite V] [Finite K] [Nonempty K] [Nontrivial (V ⊕ K)]
    (G : SimpleGraph (V ⊕ K))
    (hhalf : 2 * (connectedChoices G).ncard = ({H : SimpleGraph (V ⊕ K) | H ≤ G} : Set _).ncard) :
    ({F : SimpleGraph V | F ≤ outside G} : Set _).ncard < 2 * (outsideChoices G).ncard := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite K
  let _ : Finite (V ⊕ K) := Finite.of_fintype (α := V ⊕ K)
  have hspan : ({H : SimpleGraph (V ⊕ K) | H ≤ G} : Set _).Nonempty := ⟨G, by change G ≤ G; exact le_rfl⟩
  have hpos := (Set.ncard_pos (Set.toFinite _)).mpr hspan
  have hCpos : 0 < (connectedChoices G).ncard := by omega
  obtain ⟨H, hH⟩ := (Set.ncard_pos (Set.toFinite _)).mp hCpos
  have hG := hH.2.mono hH.1
  have hlt := connectedChoices_card_lt G (connected_hits G hG)
  have hmul := Nat.mul_lt_mul_of_pos_left hlt (by decide : 0 < 2)
  rw [hhalf, spanningChoices_card, potentialChoices_card, ← Nat.mul_assoc] at hmul
  exact Nat.lt_of_mul_lt_mul_right hmul

def defectChoices (G : SimpleGraph (V ⊕ K)) : Set (SimpleGraph (V ⊕ K)) :=
  {H | H ≤ G ∧ (¬ (H.comap Sum.inr).Connected ∨ ¬ (boundary G ⊆ boundary H))}

/-- Outside coverage can fail to yield connectivity only if the retained
    inside graph is disconnected or an available boundary vertex loses all
    of its inside neighbors. -/
theorem potential_loss_subset [Nonempty K] (G : SimpleGraph (V ⊕ K)) :
    potentialChoices G \ connectedChoices G ⊆ defectChoices G := by
  classical
  rintro H ⟨⟨hle, hh⟩, hn⟩
  refine ⟨hle, ?_⟩
  by_contra! hd
  apply hn
  refine ⟨hle, (connected_iff_hits H hd.1).mpr ?_⟩
  intro v
  obtain ⟨s, hs, hr⟩ := hh v
  exact ⟨s, hd.2 hs, hr⟩

theorem potential_loss_count [Finite V] [Finite K] [Nonempty K] (G : SimpleGraph (V ⊕ K)) :
    (potentialChoices G).ncard - (connectedChoices G).ncard ≤ (defectChoices G).ncard := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite K
  let _ : Finite (V ⊕ K) := Finite.of_fintype (α := V ⊕ K)
  have h := Set.ncard_le_ncard (potential_loss_subset G) (Set.toFinite _)
  rwa [Set.ncard_sdiff (connectedChoices_subset G)] at h

end WeissCliqueGrowth
