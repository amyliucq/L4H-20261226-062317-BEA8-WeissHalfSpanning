import CliqueGrowth

open SimpleGraph
namespace WeissCliqueGrowth
variable {V K : Type*}

def span (F : SimpleGraph V) : Set (SimpleGraph V) := {H | H ≤ F}

def useful (F : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj x y := F.Adj x y ∧ ¬ (x ∈ S ∧ y ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun p => h.2 ⟨p.2,p.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem useful_le (F : SimpleGraph V) (S : Set V) : useful F S ≤ F := fun _ _ h => h.1

private theorem useful_walk (F : SimpleGraph V) (S : Set V) {x y : V}
    (p : F.Walk x y) (hy : y ∈ S) : ∃ s ∈ S, (useful F S).Reachable x s := by
  classical
  induction p with
  | nil => exact ⟨_,hy,.rfl⟩
  | @cons a b c h _ ih =>
    by_cases ha : a ∈ S
    · exact ⟨a,ha,.rfl⟩
    obtain ⟨s,hs,hp⟩ := ih hy
    exact ⟨s,hs,(show (useful F S).Adj a b from ⟨h,fun q => ha q.1⟩).reachable.trans hp⟩

theorem hits_useful (F : SimpleGraph V) (S : Set V) : hits F S ↔ hits (useful F S) S := by
  constructor
  · intro h x
    obtain ⟨y,hy,⟨p⟩⟩ := h x
    exact useful_walk F S p hy
  · intro h x
    obtain ⟨y,hy,p⟩ := h x
    exact ⟨y,hy,p.mono (useful_le F S)⟩

private theorem restore (F : SimpleGraph V) (S : Set V) :
    useful F S ⊔ (F \ useful F S) = F := by
  ext x y
  change (useful F S).Adj x y ∨ (F.Adj x y ∧ ¬(useful F S).Adj x y) ↔ F.Adj x y
  constructor
  · exact fun h => h.elim (fun p => p.1) And.left
  · intro h
    classical
    by_cases p : (useful F S).Adj x y
    · exact .inl p
    · exact .inr ⟨h,p⟩

private theorem split_back {F A B : SimpleGraph V} {S : Set V}
    (ha : A ≤ useful F S) (hb : B ≤ F \ useful F S) :
    useful (A ⊔ B) S = A ∧ (A ⊔ B) \ useful (A ⊔ B) S = B := by
  have no (x y : V) (h : B.Adj x y) : x ∈ S ∧ y ∈ S := by
    by_contra hn
    exact (hb h).2 ⟨(hb h).1,hn⟩
  have eq : useful (A ⊔ B) S = A := by
    ext x y
    change (A.Adj x y ∨ B.Adj x y) ∧ ¬(x ∈ S ∧ y ∈ S) ↔ A.Adj x y
    exact ⟨fun h => h.1.resolve_right (fun p => h.2 (no x y p)), fun h => ⟨.inl h,(ha h).2⟩⟩
  refine ⟨eq,?_⟩
  rw [eq]
  ext x y
  change (A.Adj x y ∨ B.Adj x y) ∧ ¬A.Adj x y ↔ B.Adj x y
  exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,fun p => (hb h).2 (ha p)⟩⟩

def splitEquiv (F : SimpleGraph V) (S : Set V) :
    span F ≃ span (useful F S) × span (F \ useful F S) where
  toFun H := ⟨⟨useful H.1 S,fun _ _ h => ⟨H.2 h.1,h.2⟩⟩,
    ⟨H.1 \ useful H.1 S,fun _ _ h => ⟨H.2 h.1,fun p => h.2 ⟨h.1,p.2⟩⟩⟩⟩
  invFun p := ⟨p.1.1 ⊔ p.2.1,sup_le (p.1.2.trans (useful_le _ _)) (p.2.2.trans sdiff_le)⟩
  left_inv H := Subtype.ext (restore H.1 S)
  right_inv p := Prod.ext (Subtype.ext (split_back p.1.2 p.2.2).1)
    (Subtype.ext (split_back p.1.2 p.2.2).2)

def good (F : SimpleGraph V) (S : Set V) : Set (SimpleGraph V) := {H | H ≤ F ∧ hits H S}

def goodEquiv (F : SimpleGraph V) (S : Set V) :
    good F S ≃ good (useful F S) S × span (F \ useful F S) where
  toFun H := ⟨⟨(splitEquiv F S ⟨H.1,H.2.1⟩).1.1,(splitEquiv F S ⟨H.1,H.2.1⟩).1.2,
    (hits_useful _ _).mp H.2.2⟩,(splitEquiv F S ⟨H.1,H.2.1⟩).2⟩
  invFun p := ⟨p.1.1 ⊔ p.2.1,sup_le (p.1.2.1.trans (useful_le _ _)) (p.2.2.trans sdiff_le),by
    apply (hits_useful _ _).mpr
    rw [(split_back p.1.2.1 p.2.2).1]
    exact p.1.2.2⟩
  left_inv H := Subtype.ext (restore H.1 S)
  right_inv p := Prod.ext (Subtype.ext (split_back p.1.2.1 p.2.2).1)
    (Subtype.ext (split_back p.1.2.1 p.2.2).2)

theorem span_card [Finite V] (F : SimpleGraph V) : (span F).ncard = 2 ^ F.edgeSet.ncard := by
  let e : span F ≃ (𝒫 F.edgeSet : Set (Set (Sym2 V))) := {
    toFun := fun H => ⟨H.val.edgeSet, edgeSet_subset_edgeSet.mpr H.prop⟩
    invFun := fun s => ⟨fromEdgeSet s.val, (fromEdgeSet_le F).mpr (Set.sdiff_subset.trans s.prop)⟩
    left_inv := fun H => Subtype.ext (fromEdgeSet_edgeSet H.val)
    right_inv := fun s => Subtype.ext (by
      change (fromEdgeSet s.val).edgeSet = s.val
      rw [edgeSet_fromEdgeSet]
      exact Set.Subset.antisymm Set.sdiff_subset fun x hx =>
        ⟨hx, F.edgeSet_subset_compl_diagSet (s.prop hx)⟩) }
  exact (Set.ncard_congr' e).trans (Set.ncard_powerset _)

theorem factor (F : SimpleGraph V) (S : Set V) :
    (span F).ncard = (span (useful F S)).ncard * (span (F \ useful F S)).ncard ∧
    (good F S).ncard = (good (useful F S) S).ncard * (span (F \ useful F S)).ncard := by
  constructor
  · rw [← Nat.card_coe_set_eq, Nat.card_congr (splitEquiv F S), Nat.card_prod,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  · rw [← Nat.card_coe_set_eq, Nat.card_congr (goodEquiv F S), Nat.card_prod,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]

theorem effective_gap [Finite V] [Finite K] [Nonempty K] [Nontrivial (V ⊕ K)]
    (G : SimpleGraph (V ⊕ K)) (half : 2 * (connectedChoices G).ncard = (span G).ncard) :
    (span G).ncard ≤ 2 ^ ((useful (outside G) (boundary G)).edgeSet.ncard + 1) *
      (defectChoices G).ncard := by
  let F := outside G
  let S := boundary G
  let U := useful F S
  let t := (span (F \ U)).ncard * (span (rest G)).ncard
  let a := (span U).ncard
  let b := (good U S).ncard
  have h₁ : (span G).ncard = a * t := by
    unfold a t U S F span
    rw [spanningChoices_card, ← mul_assoc]
    exact congrArg (fun x => x * (span (rest G)).ncard) (factor (outside G) (boundary G)).1
  have h₂ : (potentialChoices G).ncard = b * t := by
    unfold b t U S F
    rw [potentialChoices_card, ← mul_assoc]
    exact congrArg (fun x => x * (span (rest G)).ncard) (factor (outside G) (boundary G)).2
  have h₃ : a < 2 * b := by
    have h := half_requires_majority G half
    change (span F).ncard < 2 * (good F S).ncard at h
    rw [(factor F S).1, (factor F S).2, ← mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_right h
  have h₄ : t ≤ 2 * (defectChoices G).ncard := by
    have h := potential_loss_count G
    rw [h₂] at h
    have p := Nat.mul_le_mul_right t (show a + 1 ≤ 2 * b by omega)
    rw [add_mul, one_mul, mul_assoc, ← h₁, ← half] at p
    omega
  rw [h₁, pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ h₄ |>.trans_eq (by unfold a; rw [span_card])

theorem exact_balance [Finite V] [Finite K] [Nonempty K] [Nontrivial (V ⊕ K)]
    (G : SimpleGraph (V ⊕ K)) (half : 2 * (connectedChoices G).ncard = (span G).ncard) :
    let U := useful (outside G) (boundary G)
    let t := (span (outside G \ U)).ncard * (span (rest G)).ncard
    2 * ((potentialChoices G).ncard - (connectedChoices G).ncard) =
      (2 * (good U (boundary G)).ncard - 2 ^ U.edgeSet.ncard) * t := by
  dsimp only
  rw [Nat.mul_sub, half, Nat.sub_mul, mul_assoc, ← span_card]
  have h₁ : (span G).ncard = (span (useful (outside G) (boundary G))).ncard *
      ((span (outside G \ useful (outside G) (boundary G))).ncard * (span (rest G)).ncard) := by
    unfold span
    rw [spanningChoices_card, ← mul_assoc]
    exact congrArg (fun x => x * (span (rest G)).ncard) (factor (outside G) (boundary G)).1
  rw [h₁, potentialChoices_card, ← mul_assoc (good _ _).ncard]
  exact congrArg (fun x => 2 * (x * (span (rest G)).ncard) - _) (factor (outside G) (boundary G)).2

theorem positive_edge_gap [Finite V] [Finite K] [Nonempty K] [Nontrivial (V ⊕ K)]
    (G : SimpleGraph (V ⊕ K)) (half : 2 * (connectedChoices G).ncard = (span G).ncard)
    (hm : 0 < (useful (outside G) (boundary G)).edgeSet.ncard) :
    (span G).ncard ≤ 2 ^ (useful (outside G) (boundary G)).edgeSet.ncard *
      (defectChoices G).ncard := by
  let U := useful (outside G) (boundary G)
  let t := (span (outside G \ U)).ncard * (span (rest G)).ncard
  have h₁ : (span G).ncard = (span U).ncard * t := by
    unfold U t span
    rw [spanningChoices_card, ← mul_assoc]
    exact congrArg (fun x => x * (span (rest G)).ncard) (factor (outside G) (boundary G)).1
  have h₂ := half_requires_majority G half
  change (span (outside G)).ncard < 2 * (good (outside G) (boundary G)).ncard at h₂
  rw [(factor (outside G) (boundary G)).1, (factor (outside G) (boundary G)).2, ← mul_assoc] at h₂
  have p : (span U).ncard < 2 * (good U (boundary G)).ncard := Nat.lt_of_mul_lt_mul_right h₂
  rw [span_card U] at p h₁
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have h₃ : 2 ≤ 2 * (good U (boundary G)).ncard - 2 ^ U.edgeSet.ncard := by
    change U.edgeSet.ncard = d + 1 at hd
    rw [hd,pow_succ] at p ⊢
    omega
  have h₄ := Nat.mul_le_mul_right t h₃
  have h₅ := exact_balance G half
  dsimp only at h₅
  change 2 * ((potentialChoices G).ncard - (connectedChoices G).ncard) =
    (2 * (good U (boundary G)).ncard - 2 ^ U.edgeSet.ncard) * t at h₅
  have h₆ := potential_loss_count G
  rw [h₁]
  exact Nat.mul_le_mul_left _ (by omega)

def attachedChoices (G : SimpleGraph (V ⊕ K)) : Set (SimpleGraph (V ⊕ K)) :=
  {H | H ≤ G ∧ hits (outside H) (boundary H)}

theorem connected_subset_attached [Nonempty K] (G : SimpleGraph (V ⊕ K)) :
    connectedChoices G ⊆ attachedChoices G :=
  fun H h => ⟨h.1, connected_hits H h.2⟩

private def avoid (G : SimpleGraph (V ⊕ K)) (z : V ⊕ K) : SimpleGraph (V ⊕ K) where
  Adj a b := G.Adj a b ∧ a ≠ z ∧ b ≠ z
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- If the core has more vertices than the exterior, the true attachment
    event is strictly larger than connectivity, even when the core is not a clique. -/
theorem connected_ssubset_attached [Finite V] [Finite K] [Nonempty K]
    [Nontrivial (V ⊕ K)] (G : SimpleGraph (V ⊕ K))
    (hG : hits (outside G) (boundary G)) (hsize : Nat.card V < Nat.card K) :
    connectedChoices G ⊂ attachedChoices G := by
  classical
  choose s hs k hk using (show ∀ v : V, ∃ s : V, (outside G).Reachable v s ∧
      ∃ k : K, G.Adj (.inl s) (.inr k) from fun v => by
    obtain ⟨s, ⟨k, hk⟩, hs⟩ := hG v
    exact ⟨s,hs,k,hk⟩)
  have hns : ¬ Function.Surjective k := fun h => (Nat.not_le_of_lt hsize)
    (Nat.card_le_card_of_surjective k h)
  change ¬ (∀ z, ∃ v, k v = z) at hns
  push Not at hns
  obtain ⟨z,hz⟩ := hns
  let H := avoid G (.inr z)
  have hout : outside H = outside G := by
    ext a b
    change G.Adj (.inl a) (.inl b) ∧ (Sum.inl a : V ⊕ K) ≠ .inr z ∧
      (Sum.inl b : V ⊕ K) ≠ .inr z ↔ G.Adj (.inl a) (.inl b)
    simp
  have hH : H ∈ attachedChoices G := by
    refine ⟨fun _ _ h => h.1, fun v => ⟨s v, ⟨k v, hk v, by simp, ?_⟩, ?_⟩⟩
    · exact fun e => hz v (Sum.inr.inj e)
    · rw [hout]
      exact hs v
  refine lt_of_le_not_ge (connected_subset_attached G) fun h => ?_
  obtain ⟨a,ha⟩ := exists_ne (Sum.inr z : V ⊕ K)
  obtain ⟨p⟩ := (h hH).2 (.inr z) a
  cases p with
  | nil => exact ha rfl
  | cons e _ => exact e.2.1 rfl

theorem half_requires_actual_attachment_majority [Finite V] [Finite K] [Nonempty K]
    [Nontrivial (V ⊕ K)] (G : SimpleGraph (V ⊕ K))
    (half : 2 * (connectedChoices G).ncard = (span G).ncard)
    (hsize : Nat.card V < Nat.card K) :
    (span G).ncard < 2 * (attachedChoices G).ncard := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite K
  let _ : Finite (V ⊕ K) := Finite.of_fintype (α := V ⊕ K)
  have hpos : 0 < (span G).ncard := by rw [span_card]; exact Nat.two_pow_pos _
  have hCpos : 0 < (connectedChoices G).ncard := by omega
  obtain ⟨H, hH⟩ := (Set.ncard_pos (Set.toFinite _)).mp hCpos
  have hG := connected_hits G (hH.2.mono hH.1)
  have h := Set.ncard_lt_ncard (connected_ssubset_attached G hG hsize) (Set.toFinite _)
  omega

def insideFailure (G : SimpleGraph (V ⊕ K)) : Set (SimpleGraph (V ⊕ K)) :=
  {H | H ≤ G ∧ ¬ (H.comap Sum.inr).Connected}

/-- Actual attachment overcounts connectivity only when the retained core fails. -/
theorem actual_attachment_loss [Finite V] [Finite K] [Nonempty K]
    (G : SimpleGraph (V ⊕ K)) :
    (attachedChoices G).ncard - (connectedChoices G).ncard ≤ (insideFailure G).ncard := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite K
  let _ : Finite (V ⊕ K) := Finite.of_fintype (α := V ⊕ K)
  have h : attachedChoices G \ connectedChoices G ⊆ insideFailure G := by
    rintro H ⟨⟨hle,ha⟩,hn⟩
    exact ⟨hle, fun hc => hn ⟨hle,(connected_iff_hits H hc).mpr ha⟩⟩
  have hc := Set.ncard_le_ncard h (Set.toFinite _)
  rwa [Set.ncard_sdiff (connected_subset_attached G)] at hc

def crossSet (G : SimpleGraph (V ⊕ K)) : Set (V × K) :=
  {e | G.Adj (.inl e.1) (.inr e.2)}

def crossSection (F : SimpleGraph V) (S : Set (V × K)) (c : F.ConnectedComponent) :
    Set (V × K) := {e | e ∈ S ∧ F.connectedComponentMk e.1 = c}

def crossPicks (F : SimpleGraph V) (S : Set (V × K)) : Set (Set (V × K)) :=
  {T | T ⊆ S ∧ hits F {v | ∃ k, (v,k) ∈ T}}

def sectionPicks (F : SimpleGraph V) (S : Set (V × K)) (c : F.ConnectedComponent) :
    Set (Set (V × K)) := {T | T ⊆ crossSection F S c ∧ T.Nonempty}

theorem hits_iff_cross_sections (F : SimpleGraph V) (T : Set (V × K)) :
    hits F {v | ∃ k, (v,k) ∈ T} ↔ ∀ c, (crossSection F T c).Nonempty := by
  constructor
  · intro h c
    induction c using ConnectedComponent.ind with
    | h x =>
      obtain ⟨y, ⟨k,hk⟩, hr⟩ := h x
      exact ⟨(y,k), hk, (ConnectedComponent.eq.mpr hr).symm⟩
  · intro h v
    obtain ⟨⟨y,k⟩, hy, he⟩ := h (F.connectedComponentMk v)
    exact ⟨y, ⟨k,hy⟩, ConnectedComponent.eq.mp he.symm⟩

def crossPicksEquiv (F : SimpleGraph V) (S : Set (V × K)) :
    crossPicks F S ≃ ((c : F.ConnectedComponent) → sectionPicks F S c) where
  toFun T c := ⟨crossSection F T.1 c, fun _ h => ⟨T.2.1 h.1,h.2⟩,
    (hits_iff_cross_sections F T.1).mp T.2.2 c⟩
  invFun f := ⟨{e | e ∈ (f (F.connectedComponentMk e.1)).1},
    fun e he => ((f (F.connectedComponentMk e.1)).2.1 he).1, by
      apply (hits_iff_cross_sections F _).mpr
      intro c
      obtain ⟨e,he⟩ := (f c).2.2
      have hc := ((f c).2.1 he).2
      refine ⟨e, ?_, hc⟩
      change e ∈ (f (F.connectedComponentMk e.1)).1
      rwa [hc]⟩
  left_inv T := by
    apply Subtype.ext
    ext e
    change (e ∈ T.1 ∧ F.connectedComponentMk e.1 = F.connectedComponentMk e.1) ↔ e ∈ T.1
    simp
  right_inv f := by
    funext c
    apply Subtype.ext
    ext e
    change (e ∈ (f (F.connectedComponentMk e.1)).1 ∧ F.connectedComponentMk e.1 = c) ↔ e ∈ (f c).1
    constructor
    · rintro ⟨he,hc⟩
      rwa [hc] at he
    · intro he
      have hc := ((f c).2.1 he).2
      exact ⟨by rwa [hc],hc⟩

theorem sectionPicks_card [Finite V] [Finite K] (F : SimpleGraph V)
    (S : Set (V × K)) (c : F.ConnectedComponent) :
    (sectionPicks F S c).ncard = 2 ^ (crossSection F S c).ncard - 1 := by
  have he : sectionPicks F S c = 𝒫 (crossSection F S c) \ {∅} := by
    ext T
    change (T ⊆ crossSection F S c ∧ T.Nonempty) ↔ (T ⊆ crossSection F S c ∧ T ∉ ({∅} : Set (Set (V × K))))
    rw [Set.mem_singleton_iff, Set.nonempty_iff_ne_empty]
  rw [he, Set.ncard_sdiff, Set.ncard_powerset, Set.ncard_singleton]
  exact Set.singleton_subset_iff.mpr (Set.empty_subset _)

open scoped BigOperators in
theorem crossPicks_card [Finite V] [Finite K] (F : SimpleGraph V) (S : Set (V × K))
    [Fintype F.ConnectedComponent] :
    (crossPicks F S).ncard = ∏ c : F.ConnectedComponent, (2 ^ (crossSection F S c).ncard - 1) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (crossPicksEquiv F S), Nat.card_pi]
  simp only [Nat.card_coe_set_eq, sectionPicks_card]

def assemble (F : SimpleGraph V) (J : SimpleGraph K) (T : Set (V × K)) :
    SimpleGraph (V ⊕ K) where
  Adj x y := match x, y with
    | .inl v, .inl w => F.Adj v w
    | .inr k, .inr l => J.Adj k l
    | .inl v, .inr k => (v,k) ∈ T
    | .inr k, .inl v => (v,k) ∈ T
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact (show F.Adj _ _ from h).symm
    · exact h
    · exact h
    · exact (show J.Adj _ _ from h).symm⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact (show F.Adj _ _ from h).ne rfl
    · exact (show J.Adj _ _ from h).ne rfl⟩

theorem assemble_outside (F : SimpleGraph V) (J : SimpleGraph K) (T : Set (V × K)) :
    outside (assemble F J T) = F := rfl

theorem assemble_inside (F : SimpleGraph V) (J : SimpleGraph K) (T : Set (V × K)) :
    (assemble F J T).comap Sum.inr = J := rfl

theorem assemble_cross (F : SimpleGraph V) (J : SimpleGraph K) (T : Set (V × K)) :
    crossSet (assemble F J T) = T := rfl

theorem assemble_parts (G : SimpleGraph (V ⊕ K)) :
    assemble (outside G) (G.comap Sum.inr) (crossSet G) = G := by
  ext x y
  cases x <;> cases y
  · rfl
  · rfl
  · exact G.adj_comm _ _
  · rfl

theorem assemble_le (G : SimpleGraph (V ⊕ K)) (F : SimpleGraph V) (J : SimpleGraph K)
    (T : Set (V × K)) (hf : F ≤ outside G) (hj : J ≤ G.comap Sum.inr)
    (ht : T ⊆ crossSet G) : assemble F J T ≤ G := by
  intro x y h
  cases x <;> cases y
  · exact hf h
  · exact ht h
  · exact (ht h).symm
  · exact hj h

def attachedEquiv (G : SimpleGraph (V ⊕ K)) : attachedChoices G ≃
    ((F : {F | F ≤ outside G}) × crossPicks F.1 (crossSet G)) ×
      {J : SimpleGraph K | J ≤ G.comap Sum.inr} where
  toFun H := ⟨⟨⟨outside H.1, fun _ _ h => H.2.1 h⟩,
    ⟨crossSet H.1, fun _ h => H.2.1 h, H.2.2⟩⟩,
    ⟨H.1.comap Sum.inr, fun _ _ h => H.2.1 h⟩⟩
  invFun p := ⟨assemble p.1.1.1 p.2.1 p.1.2.1,
    assemble_le G _ _ _ p.1.1.2 p.2.2 p.1.2.2.1, p.1.2.2.2⟩
  left_inv H := Subtype.ext (assemble_parts H.1)
  right_inv p := by
    rcases p with ⟨⟨⟨F,hF⟩,⟨T,hT⟩⟩,⟨J,hJ⟩⟩
    apply Prod.ext
    · apply Sigma.ext
      · rfl
      · rfl
    · rfl

open scoped BigOperators in
noncomputable def crossWeight [Finite V] [Finite K] (F : SimpleGraph V) (S : Set (V × K)) : ℕ := by
  letI : Finite F.ConnectedComponent := Finite.of_surjective F.connectedComponentMk
    (fun c => by induction c using ConnectedComponent.ind with | h x => exact ⟨x,rfl⟩)
  letI := Fintype.ofFinite F.ConnectedComponent
  exact ∏ c : F.ConnectedComponent, (2 ^ (crossSection F S c).ncard - 1)

theorem crossWeight_eq [Finite V] [Finite K] (F : SimpleGraph V) (S : Set (V × K)) :
    (crossPicks F S).ncard = crossWeight F S := by
  let _ : Finite F.ConnectedComponent := Finite.of_surjective F.connectedComponentMk
    (fun c => by induction c using ConnectedComponent.ind with | h x => exact ⟨x,rfl⟩)
  let _ := Fintype.ofFinite F.ConnectedComponent
  exact crossPicks_card F S

open scoped BigOperators in
theorem attachedChoices_card [Finite V] [Finite K] (G : SimpleGraph (V ⊕ K))
    [Fintype {F | F ≤ outside G}] :
    (attachedChoices G).ncard =
      (∑ F : {F | F ≤ outside G}, crossWeight F.1 (crossSet G)) *
      (span (G.comap Sum.inr)).ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (attachedEquiv G), Nat.card_prod, Nat.card_sigma]
  simp only [Nat.card_coe_set_eq, crossWeight_eq, span]

def crossPartitionEquiv (F : SimpleGraph V) (S : Set (V × K)) :
    S ≃ ((c : F.ConnectedComponent) × crossSection F S c) where
  toFun e := ⟨F.connectedComponentMk e.1.1, ⟨e.1, e.2, rfl⟩⟩
  invFun p := ⟨p.2.1, p.2.2.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨c, e, he, hc⟩
    subst c
    rfl

open scoped BigOperators in
theorem crossSection_sum [Finite V] [Finite K] (F : SimpleGraph V) (S : Set (V × K))
    [Fintype F.ConnectedComponent] :
    S.ncard = ∑ c : F.ConnectedComponent, (crossSection F S c).ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (crossPartitionEquiv F S), Nat.card_sigma]
  simp only [Nat.card_coe_set_eq]

def allPartsEquiv (G : SimpleGraph (V ⊕ K)) : span G ≃
    (span (outside G) × (𝒫 (crossSet G) : Set (Set (V × K)))) × span (G.comap Sum.inr) where
  toFun H := ⟨⟨⟨outside H.1, fun _ _ h => H.2 h⟩,
    ⟨crossSet H.1, fun _ h => H.2 h⟩⟩,
    ⟨H.1.comap Sum.inr, fun _ _ h => H.2 h⟩⟩
  invFun p := ⟨assemble p.1.1.1 p.2.1 p.1.2.1,
    assemble_le G _ _ _ p.1.1.2 p.2.2 p.1.2.2⟩
  left_inv H := Subtype.ext (assemble_parts H.1)
  right_inv := by rintro ⟨⟨⟨F,hF⟩,⟨T,hT⟩⟩,⟨J,hJ⟩⟩; rfl

theorem allParts_card [Finite V] [Finite K] (G : SimpleGraph (V ⊕ K)) :
    (span G).ncard = (span (outside G)).ncard * 2 ^ (crossSet G).ncard *
      (span (G.comap Sum.inr)).ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (allPartsEquiv G), Nat.card_prod, Nat.card_prod]
  simp only [Nat.card_coe_set_eq]
  rw [Set.ncard_powerset (crossSet G)]

end WeissCliqueGrowth
