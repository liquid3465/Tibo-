/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.HittingTime

/-!
# Resistance and mean hitting times on the unit four-cycle

Opposite vertices have identical neighbors. Hence a potential taking values `1` and `-1`
there and zero elsewhere is harmonic at both other vertices. The voltage identity computes
each directional mean hitting time separately, without assuming equality of the two means.
-/

public section

open MeasureTheory

namespace TauCeti.Examples.ElectricalNetworkUnitC4

open ElectricalNetwork

/-- The four-cycle with unit edges `01`, `12`, `23` and `30`, and no loops. -/
noncomputable def unitC4 : ElectricalNetwork (Fin 4) where
  cond i j := if i.val % 2 = j.val % 2 then 0 else 1
  symm i j := by simp [eq_comm]
  nonneg i j := by split <;> norm_num

/-- The edges of the four-cycle join exactly the vertices of different parities. -/
theorem unitC4_cond (i j : Fin 4) :
    unitC4.cond i j = if i.val % 2 = j.val % 2 then 0 else 1 := (rfl)

/-- Any two vertices can be joined using at most two edges. -/
theorem unitC4_preconnected : unitC4.graph.Preconnected := by
  have edge (i j : Fin 4) (h : i.val % 2 ≠ j.val % 2) : unitC4.graph.Reachable i j :=
    (unitC4.graph_adj.mpr ⟨by rintro rfl; contradiction, by simp [unitC4_cond, h]⟩).reachable
  intro i j
  by_cases h : i.val % 2 = j.val % 2
  · by_cases hi : i.val % 2 = 0
    · exact (edge i 1 (by omega)).trans (edge 1 j (by omega))
    · exact (edge i 0 (by omega)).trans (edge 0 j (by omega))
  · exact edge i j h

/-- Each vertex has two neighbors and weight `2`. -/
theorem weight_unitC4 (i : Fin 4) : unitC4.weight i = 2 := by
  fin_cases i <;> norm_num [weight_def, Fin.sum_univ_four, unitC4_cond]

/-- The total weight counts each of the four edges twice. -/
theorem totalWeight_unitC4 : unitC4.totalWeight = 8 := by
  norm_num [totalWeight_def, weight_unitC4]

private theorem opposite {a b : Fin 4} (hab : a ≠ b) (hp : a.val % 2 = b.val % 2) :
    unitC4.effResistance a b = 1 ∧
      unitC4.walk.meanHittingTime (Measure.dirac a) {b} = 4 := by
  let W : Fin 4 → ℝ := fun x => (if x = a then 1 else 0) - (if x = b then 1 else 0)
  have ha : W a = 1 := by simp [W, hab]
  have hb : W b = -1 := by simp [W, hab.symm]
  have hout (x : Fin 4) : ∑ y, unitC4.cond x y * (W x - W y) = 2 * W x := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← weight_def, weight_unitC4]
    simp [W, mul_sub, Finset.sum_sub_distrib, unitC4_cond, hp]
  have hW : ∀ x ∉ ({a, b} : Set (Fin 4)), unitC4.HarmonicAt W x := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rw [harmonicAt_def, ← neg_eq_zero, ← Finset.sum_neg_distrib]
    simp_rw [← mul_neg, neg_sub, hout]
    simp [W, hx.1, hx.2]
  have hr : unitC4.effResistance a b = 1 := by
    rw [unitC4.effResistance_eq_div unitC4_preconnected hW (by norm_num [ha, hb]), hout]
    norm_num [ha, hb]
  refine ⟨hr, ?_⟩
  have hv (x : Fin 4) : 2 * unitC4.voltage a b x = W x + 1 := by
    have h := unitC4.apply_eq_add_div_effResistance_mul_voltage unitC4_preconnected hW x
    rw [ha, hb, hr] at h
    linarith
  have hs : ∑ x, W x = 0 := by simp [W, Finset.sum_sub_distrib]
  rw [unitC4.meanHittingTime_walk_eq_sum unitC4_preconnected]
  simp_rw [weight_unitC4, hv]
  norm_num [Finset.sum_add_distrib, hs]

/-- Adjacent vertices `0` and `1` have effective resistance `3/4`. -/
theorem effResistance_unitC4_zero_one : unitC4.effResistance 0 1 = 3 / 4 := by
  let W : Fin 4 → ℝ := ![3, 0, 1, 2]
  have hW : ∀ x ∉ ({0, 1} : Set (Fin 4)), unitC4.HarmonicAt W x := by
    intro x hx
    fin_cases x
    · simp at hx
    · simp at hx
    · norm_num [harmonicAt_def, W, Fin.sum_univ_four, unitC4_cond]
    · norm_num [harmonicAt_def, W, Fin.sum_univ_four, unitC4_cond]
  rw [unitC4.effResistance_eq_div unitC4_preconnected hW (by norm_num [W])]
  norm_num [Fin.sum_univ_four, W, unitC4_cond]

/-- Opposite vertices of the unit four-cycle have effective resistance `1`. -/
theorem effResistance_unitC4 {a b : Fin 4} (hab : a ≠ b) (hp : a.val % 2 = b.val % 2) :
    unitC4.effResistance a b = 1 :=
  (opposite hab hp).1

/-- From either of two opposite vertices, the mean time to hit the other is `4`. -/
theorem meanHittingTime_unitC4 {a b : Fin 4} (hab : a ≠ b) (hp : a.val % 2 = b.val % 2) :
    unitC4.walk.meanHittingTime (Measure.dirac a) {b} = 4 :=
  (opposite hab hp).2

/-- The commute time between opposite vertices of the unit four-cycle is `8`. -/
theorem commuteTime_unitC4 {a b : Fin 4} (hab : a ≠ b) (hp : a.val % 2 = b.val % 2) :
    unitC4.walk.meanHittingTime (Measure.dirac a) {b} +
      unitC4.walk.meanHittingTime (Measure.dirac b) {a} = 8 := by
  rw [meanHittingTime_unitC4 hab hp, meanHittingTime_unitC4 hab.symm hp.symm]
  norm_num

end TauCeti.Examples.ElectricalNetworkUnitC4
