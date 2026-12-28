import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-- The numerical step of the two-isolation argument in a weighted core.
    p and q are marginal isolation probabilities, r the intersection. -/
theorem weiss_two_isolations_bound (p q r : ℚ)
    (hp : 1 / 16 ≤ p) (hq : 1 / 16 ≤ q) (hq' : q ≤ 1 / 12)
    (hr : r ≤ 3 * p * q) : (1 / 9 : ℚ) < p + q - r := by
  have h1 : 0 ≤ (p - 1 / 16) * (1 - 3 * q) :=
    mul_nonneg (sub_nonneg.mpr hp) (by linarith)
  have h2 : 0 ≤ (q - 1 / 16) * (13 / 16) :=
    mul_nonneg (sub_nonneg.mpr hq) (by norm_num)
  have hlow : (29 / 256 : ℚ) ≤ p + q - r := by nlinarith only [h1, h2, hr]
  exact lt_of_lt_of_le (by norm_num) hlow

namespace WeissCliqueGrowth

/-- Rounding an attachment event upward to a dyadic count cannot hide a
    small positive excess over one half if the rounding error is small. -/
theorem dyadic_attachment_gap (D b : ℕ) (A R : ℚ)
    (hA : 1 / 2 < A) (hsat : A ≤ (b : ℚ) / 2 ^ D)
    (herror : (b : ℚ) / 2 ^ D - A ≤ 1 / 2 ^ (D + 2))
    (hcore : A - R < 1 / 2 ^ (D + 2)) : 1 / 2 < R := by
  have hpos : 0 < (2 : ℚ)^D := pow_pos (by norm_num) _
  have hp := (lt_div_iff₀ hpos).mp (hA.trans_le hsat)
  have hn : 2 ^ D < 2 * b := by
    exact_mod_cast (show (2 : ℚ)^D < 2 * (b : ℚ) by linarith only [hp])
  have hx : (2 : ℚ)^D + 1 ≤ 2 * (b : ℚ) := by
    exact_mod_cast (show 2 ^ D + 1 ≤ 2 * b by omega)
  have hh : (1 / 2 : ℚ) + 1 / (2 * 2 ^ D) ≤ (b : ℚ) / 2 ^ D := by
    apply (le_div_iff₀ hpos).mpr
    have hi : (1 / (2 * 2 ^ D) : ℚ) * 2 ^ D = 1 / 2 := by
      rw [one_div, mul_inv_rev, mul_comm ((2 : ℚ)^D)⁻¹, mul_assoc,
        inv_mul_cancel₀ (ne_of_gt hpos), mul_one, one_div]
    rw [add_mul, hi]
    linarith only [hx]
  have he : (1 / 2 ^ (D + 2) : ℚ) + 1 / 2 ^ (D + 2) = 1 / (2 * 2 ^ D) := by
    rw [pow_add]
    norm_num
    linarith only []
  linarith only [hh, he, herror, hcore]

/-- Scan a nondecreasing sequence until the next degree provides a gap.
    The returned prefix has sum `t`; every omitted degree is at least `t + c`. -/
theorem degree_cutoff (c : ℕ) : ∀ (ds : List ℕ), ds.Pairwise (· ≤ ·) →
    ∀ (s : ℕ), ∃ p q : List ℕ, ds = p ++ q ∧
      (∀ d ∈ q, s + p.sum + c ≤ d) ∧
      s + p.sum + c ≤ 2 ^ p.length * (s + c) := by
  intro ds
  induction ds with
  | nil =>
      intro _ s
      exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a ds ih =>
      intro hs s
      rw [List.pairwise_cons] at hs
      by_cases h : s + c ≤ a
      · refine ⟨[], a :: ds, rfl, ?_, by simp⟩
        intro d hd
        rw [List.mem_cons] at hd
        rcases hd with rfl | hd
        · simpa using h
        · simpa using h.trans (hs.1 d hd)
      · obtain ⟨p, q, he, hq, hp⟩ := ih hs.2 (s + a)
        refine ⟨a :: p, q, by simp [he], ?_, ?_⟩
        · intro d hd
          simpa [Nat.add_assoc] using hq d hd
        · simp only [List.sum_cons, List.length_cons, pow_succ]
          have hstep : s + a + c ≤ 2 * (s + c) := by omega
          have hm := Nat.mul_le_mul_left (2 ^ p.length) hstep
          rw [← Nat.mul_assoc] at hm
          omega

/-- A prefix can be retained with controlled total degree, leaving only degrees
    large enough to be rounded out of the attachment product. -/
theorem degree_cutoff_zero (c : ℕ) (ds : List ℕ) (hs : ds.Pairwise (· ≤ ·)) :
    ∃ p q : List ℕ, ds = p ++ q ∧ (∀ d ∈ q, p.sum + c ≤ d) ∧
      p.sum + c ≤ 2 ^ ds.length * c := by
  obtain ⟨p, q, hds, hq, hp⟩ := degree_cutoff c ds hs 0
  have hlen : p.length ≤ ds.length := by simp [hds]
  refine ⟨p, q, hds, by simpa using hq, ?_⟩
  exact (by simpa using hp : p.sum + c ≤ 2 ^ p.length * c).trans
    (Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide) hlen))

/-- Replacing factors in the unit interval can increase their product by no
    more than the sum of the individual increases. -/
theorem product_increase_le_sum (xs : List (ℚ × ℚ))
    (hb : ∀ z ∈ xs, 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 1) :
    0 ≤ (xs.map Prod.snd).prod - (xs.map Prod.fst).prod ∧
    (xs.map Prod.snd).prod - (xs.map Prod.fst).prod ≤ (xs.map fun z => z.2 - z.1).sum := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
      have hz := hb z (by simp)
      have ht : ∀ w ∈ xs, 0 ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ 1 := by
        intro w hw
        exact hb w (List.mem_cons_of_mem _ hw)
      have hunit : 0 ≤ (xs.map Prod.snd).prod ∧ (xs.map Prod.snd).prod ≤ 1 := by
        clear ih hz hb
        induction xs with
        | nil => simp
        | cons w ys iy =>
            have hw := ht w (by simp)
            obtain ⟨hl, hu⟩ := iy (fun v hv => ht v (List.mem_cons_of_mem _ hv))
            simp only [List.map_cons, List.prod_cons]
            exact ⟨mul_nonneg (hw.1.trans hw.2.1) hl,
              (mul_le_of_le_one_left hl hw.2.2).trans hu⟩
      obtain ⟨hl, hu⟩ := ih ht
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have h₀ := mul_nonneg (sub_nonneg.mpr hz.2.1) hunit.1
      have h₁ := mul_nonneg hz.1 hl
      have h₂ := mul_le_mul_of_nonneg_left hunit.2 (sub_nonneg.mpr hz.2.1)
      have h₃ := mul_le_of_le_one_left hl (hz.2.1.trans hz.2.2)
      constructor <;> nlinarith only [h₀, h₁, h₂, h₃, hu]

/-- A product over disjoint edge groups has a dyadic denominator whose
    exponent is the sum of the group sizes. -/
theorem attachment_product_dyadic (ds : List ℕ) :
    ∃ b : ℕ, (ds.map fun d => (1 - 1 / 2 ^ d : ℚ)).prod = (b : ℚ) / 2 ^ ds.sum := by
  induction ds with
  | nil => exact ⟨1, by simp⟩
  | cons d ds ih =>
      obtain ⟨b, hb⟩ := ih
      have hpow : 1 ≤ (2 : ℕ)^d := Nat.one_le_pow _ _ (by decide)
      have hpos : (2 : ℚ)^d ≠ 0 := pow_ne_zero _ (by norm_num)
      have he : (1 - 1 / 2 ^ d : ℚ) = ((2 ^ d - 1 : ℕ) : ℚ) / 2 ^ d := by
        rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div,
          div_self hpos]
      refine ⟨(2 ^ d - 1) * b, ?_⟩
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [he, hb, div_mul_div_comm, Nat.cast_mul, pow_add]

/-- A dyadic fraction can always be written with a larger dyadic exponent. -/
theorem attachment_dyadic_upscale (b e D : ℕ) (hle : e ≤ D) :
    ∃ a : ℕ, (b : ℚ) / 2 ^ e = (a : ℚ) / 2 ^ D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨b * 2 ^ k, ?_⟩
  push_cast
  rw [pow_add, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))]

end WeissCliqueGrowth
