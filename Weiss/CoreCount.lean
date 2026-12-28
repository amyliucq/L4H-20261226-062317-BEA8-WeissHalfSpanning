import Target
import TwoIsolation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Local partial result for Philip Weiss, MathOverflow 516850.
   Conditioning follows Ming-Chih Kao's Note, Lemma 7, and the simultaneous
   reduction in lean4human/L4H-20261226-062317-BEA8-WeissHalfSpanning/issues/2
   (checked 2026-12-28). The two-event bound below is our extension. -/

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Independent coordinates: one forbidden state for an ordinary edge,
    two for a replacement. Equal endpoints need not identify coordinates. -/
def coreStates (R : Finset E) (i : E) : ℕ := if i ∈ R then 3 else 2
def coreOff (R : Finset E) (i : E) : ℕ := if i ∈ R then 2 else 1
abbrev CoreDraw (R : Finset E) := (i : E) → Fin (coreStates R i)
def offEvent (R A : Finset E) : Set (CoreDraw R) := {x | ∀ i ∈ A, (x i).val < coreOff R i}
noncomputable def coreMass (R : Finset E) (S : Set (CoreDraw R)) : ℚ :=
  (S.ncard : ℚ) / Fintype.card (CoreDraw R)
def offFactor (R : Finset E) (i : E) : ℚ := (coreOff R i : ℚ) / coreStates R i

theorem off_count (R A : Finset E) : (offEvent R A).ncard =
    ∏ i, if i ∈ A then coreOff R i else coreStates R i := by
  classical
  let k := fun i => if i ∈ A then coreOff R i else coreStates R i
  have le (i : E) : k i ≤ coreStates R i := by
    by_cases h : i ∈ A <;> by_cases g : i ∈ R <;> simp [k,coreOff,coreStates,h,g]
  let e : (offEvent R A) ≃ ((i : E) → Fin (k i)) := {
    toFun := fun x i => ⟨(x.val i).val, by
      by_cases h : i ∈ A
      · simpa [k,h] using x.prop i h
      · simp [k,h]⟩
    invFun := fun x => ⟨fun i => ⟨(x i).val, lt_of_lt_of_le (x i).isLt (le i)⟩,
      fun i h => by simpa [k,h] using (x i).isLt⟩
    left_inv := fun x => Subtype.ext (funext fun _ => Fin.ext rfl)
    right_inv := fun x => funext fun _ => Fin.ext rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp [k]

theorem off_mass (R A : Finset E) : coreMass R (offEvent R A) = ∏ i ∈ A, offFactor R i := by
  rw [coreMass, off_count, Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod, ← Finset.prod_div_distrib]
  rw [← Finset.univ_inter A, ← Finset.prod_ite_mem, Finset.univ_inter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ A
  · simp [h,offFactor]
  · have hn : (coreStates R i : ℚ) ≠ 0 := by unfold coreStates; split <;> norm_num
    simp [h,hn]

omit [Fintype E] in
theorem off_inter (R A B : Finset E) : offEvent R A ∩ offEvent R B = offEvent R (A ∪ B) := by
  ext x
  constructor
  · rintro ⟨a,b⟩ i hi
    exact (Finset.mem_union.mp hi).elim (a i) (b i)
  · exact fun h => ⟨fun i hi => h i (Finset.mem_union_left _ hi),
      fun i hi => h i (Finset.mem_union_right _ hi)⟩

theorem off_product (R A : Finset E) : coreMass R (offEvent R A) =
    (1/2 : ℚ) ^ (A \ R).card * (2/3 : ℚ) ^ (A ∩ R).card := by
  rw [off_mass, ← Finset.prod_sdiff (f := offFactor R) (Finset.inter_subset_left (s₁ := A) (s₂ := R))]
  have eq : A \ (A ∩ R) = A \ R := by ext; simp
  rw [eq]
  congr 1
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by simp [offFactor,coreOff,coreStates,(Finset.mem_sdiff.mp hi).2]
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by simp [offFactor,coreOff,coreStates,(Finset.mem_inter.mp hi).2]

theorem off_pair (R A B : Finset E) :
    coreMass R (offEvent R A ∩ offEvent R B) * coreMass R (offEvent R (A ∩ B)) =
    coreMass R (offEvent R A) * coreMass R (offEvent R B) := by
  rw [off_inter, off_mass, off_mass, off_mass, off_mass]
  exact Finset.prod_union_inter

theorem off_four (R A : Finset E) (h : A.card = 4) (ht : (A ∩ R).card ≤ 1) :
    1/16 ≤ coreMass R (offEvent R A) ∧ coreMass R (offEvent R A) ≤ 1/12 := by
  have hs := Finset.card_sdiff_add_card_inter A R
  rw [off_product]
  rcases show (A ∩ R).card = 0 ∨ (A ∩ R).card = 1 by omega with t | t
  · rw [t, show (A \ R).card = 4 by omega]; norm_num
  · rw [t, show (A \ R).card = 3 by omega]; norm_num

theorem off_shared (R C : Finset E) (ho : (C \ R).card ≤ 1) (hr : (C ∩ R).card ≤ 1) :
    1/3 ≤ coreMass R (offEvent R C) := by
  rw [off_product]
  rcases show (C \ R).card = 0 ∨ (C \ R).card = 1 by omega with a | a <;>
    rcases show (C ∩ R).card = 0 ∨ (C ∩ R).card = 1 by omega with b | b <;>
    rw [a,b] <;> norm_num

theorem core_two_four (R A B : Finset E) (hA : A.card = 4) (hB : B.card = 4)
    (tA : (A ∩ R).card ≤ 1) (tB : (B ∩ R).card ≤ 1)
    (old : ((A ∩ B) \ R).card ≤ 1) (new : (A ∩ B ∩ R).card ≤ 1)
    (D : Set (CoreDraw R)) (fail : offEvent R A ∪ offEvent R B ⊆ D) :
    (1/9 : ℚ) < coreMass R D := by
  have hp := off_four R A hA tA
  have hq := off_four R B hB tB
  have hi := off_pair R A B
  have hs := off_shared R (A ∩ B) old new
  have hn : 0 ≤ coreMass R (offEvent R A ∩ offEvent R B) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hr : coreMass R (offEvent R A ∩ offEvent R B) ≤
      3 * coreMass R (offEvent R A) * coreMass R (offEvent R B) := by
    nlinarith only [hi, mul_le_mul_of_nonneg_left hs hn]
  have lower := weiss_two_isolations_bound _ _ _ hp.1 hq.1 hq.2 hr
  have hsum := congrArg (fun k : ℕ => (k : ℚ) / Fintype.card (CoreDraw R))
    (Set.ncard_union_add_ncard_inter (offEvent R A) (offEvent R B))
  simp only [Nat.cast_add, add_div] at hsum
  unfold coreMass at lower ⊢
  have hle := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard fail) :
    ((offEvent R A ∪ offEvent R B).ncard : ℚ) ≤ D.ncard)
    (Nat.cast_nonneg (Fintype.card (CoreDraw R)))
  linarith only [lower,hsum,hle]
