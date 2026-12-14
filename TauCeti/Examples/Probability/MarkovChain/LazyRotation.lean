/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Examples.LazyCycle
public import TauCeti.Probability.MarkovChain.MeanHittingTime.LinearSystem

/-!
# The hitting-time bound on mixing needs reversibility

On the cyclic group of order `n`, hold or move clockwise with equal probabilities. From
stationarity the mean entrance time to each vertex is `n - 1`. At `n = 11`, dropping reversibility
would give a mixing-time bound of 21, but exact counts of coin sequences give mixing time 23.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, Theorem 10.22.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.LazyRotation

variable {n : ℕ} [NeZero n]

/-- Each clockwise edge has positive probability, so every state is reachable. -/
theorem isIrreducible : Kernel.IsIrreducible Measure.count (cycleWalk n 1) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  have h (k : ℕ) : (cycleWalk n 1).Reaches x (x + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      apply ih.trans
      apply Kernel.reaches_of_pos
      rw [cycleWalk_apply_singleton]
      simp only [↓reduceIte, unitInterval.toNNReal_one, ENNReal.coe_one, mul_one]
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2⁻¹)
        (le_add_self.trans le_self_add)
  simpa using h (y - x).val

private theorem row (x y : ZMod n) :
    (cycleWalk n 1 x).real {y} =
      (if x = y then 1 / 2 else 0) + (if x + 1 = y then 1 / 2 else 0) := by
  rw [measureReal_def, cycleWalk_apply_singleton]
  split_ifs <;> norm_num [ENNReal.toReal_add, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq]

/-- Each clockwise step before the first visit costs two ticks in expectation. -/
theorem meanHittingTime_dirac (x t : ZMod n) :
    (cycleWalk n 1).meanHittingTime (Measure.dirac x) {t} = 2 * (t - x).val := by
  have := isIrreducible (n := n)
  obtain ⟨hfin, hsys⟩ := Kernel.meanHittingTime_ne_top_and_eq_iff
    (Kernel.exists_pos_pow_apply_singleton (κ := cycleWalk n 1) · t)
  let f : ZMod n → ℝ := fun i => 2 * (t - i).val
  have hf : f = fun i => ((cycleWalk n 1).meanHittingTime (Measure.dirac i) {t}).toReal := by
    apply (hsys f).mp
    refine ⟨by simp [f], ?_⟩
    intro i hi
    have hk : 0 < (t - i).val := ZMod.val_pos.mpr (sub_ne_zero.mpr (Ne.symm hi))
    have h1 : (1 : ZMod n).val = 1 :=
      (ZMod.val_one_eq_one_mod _).trans (Nat.mod_eq_of_lt (lt_of_le_of_lt hk (t - i).val_lt))
    simp only [row, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Fintype.sum_ite_eq]
    rw [show f (i + 1) = 2 * ((t - i).val - 1 : ℝ) by
      unfold f
      rw [← sub_sub, ZMod.val_sub (h1.le.trans hk), h1, Nat.cast_sub hk, Nat.cast_one]]
    unfold f
    ring
  apply (ENNReal.toReal_eq_toReal_iff' (hfin x) (by finiteness)).mp
  rw [← show f x = _ from congrFun hf x]
  simp [f]

private theorem sum_val : (∑ i : ZMod n, i.val) * 2 = n * (n - 1) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [← Equiv.sum_comp (ZMod.finEquiv (n + 1)).toEquiv ZMod.val]
    exact (congrArg (· * 2) (Fin.sum_univ_eq_sum_range id (n + 1))).trans
      (Finset.sum_range_id_mul_two _)

/-- Under the uniform stationary law the mean entrance time to any vertex is `n - 1`. -/
theorem meanHittingTime_uniformOn (t : ZMod n) :
    (cycleWalk n 1).meanHittingTime (uniformOn Set.univ) {t} = ↑(n - 1 : ℕ) := by
  have hu (x : ZMod n) : uniformOn Set.univ {x} = (n : ℝ≥0∞)⁻¹ := by
    simp [uniformOn_univ, ZMod.card]
  rw [Kernel.meanHittingTime_eq_sum]
  simp only [hu, meanHittingTime_dirac, ← Finset.mul_sum, ← Nat.cast_sum]
  have hs : (∑ x, (t - x).val) = ∑ i : ZMod n, i.val :=
    Equiv.sum_comp (Equiv.subLeft t) ZMod.val
  rw [hs, mul_comm (2 : ℝ≥0∞), ← Nat.cast_ofNat, ← Nat.cast_mul, sum_val, Nat.cast_mul]
  exact ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.mpr (NeZero.ne _)) (by finiteness)

/-- The proposed hitting-time bound is 21 for the lazy rotation on eleven vertices. -/
theorem hitting_bound :
    2 * (⨆ t : ZMod 11, (cycleWalk 11 1).meanHittingTime (uniformOn Set.univ) {t}) + 1 =
      21 := by
  simp only [meanHittingTime_uniformOn, iSup_const]
  norm_num

/-- The uniform stationary law does not satisfy detailed balance. -/
theorem not_isReversible :
    ¬ (cycleWalk 11 1).IsReversible (uniformOn Set.univ) := by
  rw [cycleWalk_isReversible_uniformOn_iff (by decide)]
  norm_num

/-- Counts of length-`k` coin sequences, grouped by displacement modulo eleven. -/
private def count : ℕ → ZMod 11 → ℕ
  | 0, r => if r = 0 then 1 else 0
  | k + 1, r => count k r + count k (r - 1)

private theorem pow_real (k : ℕ) (x y : ZMod 11) :
    ((cycleWalk 11 1 ^ k) x).real {y} = (count k (y - x) : ℝ) / 2 ^ k := by
  induction k generalizing x with
  | zero =>
    simp [count, measureReal_def, Set.indicator_apply, sub_eq_zero, eq_comm]
    split <;> simp
  | succ k ih =>
    rw [measureReal_def, pow_succ, Kernel.mul_def,
      Kernel.comp_apply' _ _ _ (measurableSet_singleton y),
      cycleWalk_apply, bernoulliMeasure_one, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← measureReal_def,
      ih, ← sub_sub, count, Nat.cast_add, pow_succ]
    ring

/-- Twice the total variation distance, scaled by the common denominator `11 * 2^k`. -/
private def numerator (k : ℕ) : ℕ :=
  ∑ r : ZMod 11, (11 * (count k r : ℤ) - 2 ^ k).natAbs

private theorem distance (k : ℕ) :
    (cycleWalk 11 1).tvToStationary (uniformOn Set.univ) k =
      numerator k / (11 * (2 : ℝ) ^ k) / 2 := by
  have hu (y : ZMod 11) : (uniformOn Set.univ).real {y} = 1 / 11 := by
    norm_num [measureReal_def, uniformOn_univ, ZMod.card]
  have h (x : ZMod 11) :
      tvDist ((cycleWalk 11 1 ^ k) x) (uniformOn Set.univ) =
        numerator k / (11 * (2 : ℝ) ^ k) := by
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, numerator, Nat.cast_sum, Finset.sum_div]
    apply Fintype.sum_equiv (Equiv.subRight x)
    intro y
    rw [Equiv.subRight_apply, pow_real, hu,
      ← Int.cast_natCast (11 * (count k (y - x) : ℤ) - 2 ^ k).natAbs, Int.natCast_natAbs,
      Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Int.cast_ofNat, Int.cast_ofNat,
      ← abs_of_pos (by positivity : (0 : ℝ) < 11 * 2 ^ k), ← abs_div]
    congr 1
    field_simp
  simp only [Kernel.tvToStationary_def, h, ciSup_const]

/-- At 22 steps the distance still exceeds a quarter. -/
theorem tvToStationary_twentyTwo :
    (cycleWalk 11 1).tvToStationary (uniformOn Set.univ) 22 = 1495409 / 5767168 := by
  rw [distance, show numerator 22 = 23926544 by decide +kernel]
  norm_num

/-- At 23 steps the distance is strictly below a quarter. -/
theorem tvToStationary_twentyThree :
    (cycleWalk 11 1).tvToStationary (uniformOn Set.univ) 23 = 5651689 / 23068672 := by
  rw [distance, show numerator 23 = 45213512 by decide +kernel]
  norm_num

/-- The quarter threshold is first reached at step 23. -/
theorem mixingTime_quarter :
    (cycleWalk 11 1).mixingTime (uniformOn Set.univ) (1 / 4) = 23 := by
  apply le_antisymm
  · apply Kernel.mixingTime_le_of_tvToStationary_le (t := 23)
    rw [tvToStationary_twentyThree]
    norm_num
  · change ((22 : ℕ) : ℕ∞) + 1 ≤ _
    rw [ENat.add_one_le_iff (by simp), ← not_le, Kernel.mixingTime_le_iff,
      tvToStationary_twentyTwo]
    norm_num

/-- Without reversibility the lazy hitting-time bound fails even under irreducibility. -/
theorem counterexample :
    Kernel.IsIrreducible Measure.count (cycleWalk 11 1) ∧
    (cycleWalk 11 1).Invariant (uniformOn Set.univ) ∧
    (∀ x, 1 / 2 ≤ cycleWalk 11 1 x {x}) ∧
    ¬ (cycleWalk 11 1).IsReversible (uniformOn Set.univ) ∧
    2 * (⨆ t : ZMod 11, (cycleWalk 11 1).meanHittingTime (uniformOn Set.univ) {t}) + 1 <
      ENat.toENNReal ((cycleWalk 11 1).mixingTime (uniformOn Set.univ) (1 / 4)) := by
  refine ⟨isIrreducible, cycleWalk_invariant_uniformOn _, ?_, not_isReversible, ?_⟩
  · intro x
    rw [one_div, cycleWalk_eq_lazyKernel]
    exact Kernel.inv_two_le_lazyKernel_apply_of_mem _ rfl
  · rw [hitting_bound, mixingTime_quarter, ENat.toENNReal_ofNat]
    norm_num

end TauCeti.Examples.LazyRotation
