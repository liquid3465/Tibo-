/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Probability.MarkovChain.FundamentalMatrix
public import TauCeti.Probability.MarkovChain.MeanHittingTime.LinearSystem

/-!
# Mean entrance times and the random target lemma

For an irreducible finite chain with stationary law π, let Z be its centered fundamental
matrix. The expected time to first enter a state y from x is (Z(y,y) − Z(x,y)) / π(y).
Averaging over x with law π gives Z(y,y) / π(y); averaging instead over y with law π gives
the trace of Z, independently of x. No aperiodicity or reversibility is required.

The column equation for Z away from y suffices: the candidate solution vanishes at y, so
uniqueness for the first-step equations identifies it with the actual mean entrance time.

## References

* D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on Graphs*, §2.2.2.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, Lemma 10.1.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] [DecidableEq S]
  (κ : Kernel S S) [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
  (π : Measure S) [IsProbabilityMeasure π]

/-- The real mean entrance time to a singleton is a scaled column difference of the centered
fundamental matrix. -/
theorem toReal_meanHittingTime_dirac_eq (hπ : κ.Invariant π) (x y : S) :
    (κ.meanHittingTime (Measure.dirac x) {y}).toReal =
      (κ.fundamentalMatrix π y y - κ.fundamentalMatrix π x y) / π.real {y} := by
  let Z := κ.fundamentalMatrix π
  let f := fun i => (Z y y - Z i y) / π.real {y}
  have hf : f = fun i => (κ.meanHittingTime (Measure.dirac i) {y}).toReal := by
    apply (eq_toReal_meanHittingTime_iff (exists_pos_pow_apply_singleton (κ := κ) · y)).mpr
    refine ⟨by simp [f], fun i hi => ?_⟩
    have hZ := one_sub_transitionMatrix_mul_fundamentalMatrix hπ
      (isUnit_one_sub_transitionMatrix_add_stationaryMatrix π)
    rw [sub_mul, one_mul] at hZ
    have he := congrArg (fun M : Matrix S S ℝ => M i y) hZ
    simp only [Matrix.sub_apply, Matrix.one_apply, ite_eq_right (show i ≠ y from hi),
      Measure.stationaryMatrix_apply, zero_sub, Matrix.mul_apply, transitionMatrix_apply] at he
    have hrow : ∑ j, (κ i).real {j} = 1 := by simp
    simp only [f, Z, ← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hrow, one_mul]
    have hp := (hπ.measureReal_singleton_pos y).ne'
    field_simp
    linarith
  exact (congrFun hf x).symm

/-- The mean entrance time from a point, including time zero, via the fundamental matrix. -/
theorem meanHittingTime_dirac_eq (hπ : κ.Invariant π) (x y : S) :
    κ.meanHittingTime (Measure.dirac x) {y} =
      ENNReal.ofReal ((κ.fundamentalMatrix π y y - κ.fundamentalMatrix π x y) / π.real {y}) := by
  rw [← toReal_meanHittingTime_dirac_eq κ π hπ, ENNReal.ofReal_toReal
    (meanHittingTime_dirac_ne_top (exists_pos_pow_apply_singleton (κ := κ) · y) x)]

/-- The stationary mean entrance time is the diagonal entry of the centered fundamental
matrix divided by the stationary mass of the target. -/
theorem meanHittingTime_stationary_eq (hπ : κ.Invariant π) (y : S) :
    κ.meanHittingTime π {y} = ENNReal.ofReal (κ.fundamentalMatrix π y y / π.real {y}) := by
  have hfin (x : S) : π {x} * κ.meanHittingTime (Measure.dirac x) {y} ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _)
      (meanHittingTime_dirac_ne_top (exists_pos_pow_apply_singleton (κ := κ) · y) x)
  have hz := congrFun (vecMul_fundamentalMatrix hπ
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix π)) y
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hz
  rw [meanHittingTime_eq_sum, ← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun x _ => hfin x)]
  congr 1
  rw [ENNReal.toReal_sum (fun x _ => hfin x)]
  simp only [ENNReal.toReal_mul, toReal_meanHittingTime_dirac_eq κ π hπ, ← measureReal_def,
    ← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz,
    sub_zero]
  simp

/-- **The random target lemma.** The stationary average over targets of the mean entrance
time from any fixed start equals the trace of the centered fundamental matrix. -/
theorem sum_mul_meanHittingTime_eq_trace (hπ : κ.Invariant π) (x : S) :
    ∑ y, π {y} * κ.meanHittingTime (Measure.dirac x) {y} =
      ENNReal.ofReal (κ.fundamentalMatrix π).trace := by
  have hfin (y : S) : π {y} * κ.meanHittingTime (Measure.dirac x) {y} ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _)
      (meanHittingTime_dirac_ne_top (exists_pos_pow_apply_singleton (κ := κ) · y) x)
  have hz := congrFun (fundamentalMatrix_mulVec_const
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π) 1) x
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hz
  rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun y _ => hfin y)]
  congr 1
  rw [ENNReal.toReal_sum (fun y _ => hfin y)]
  have he (y : S) : π.real {y} * (κ.meanHittingTime (Measure.dirac x) {y}).toReal =
      κ.fundamentalMatrix π y y - κ.fundamentalMatrix π x y := by
    rw [toReal_meanHittingTime_dirac_eq κ π hπ, mul_div_cancel₀ _
      (hπ.measureReal_singleton_pos y).ne']
  simp only [ENNReal.toReal_mul, ← measureReal_def, he, Finset.sum_sub_distrib, hz, sub_zero,
    Matrix.trace, Matrix.diag_apply]

end ProbabilityTheory.Kernel
