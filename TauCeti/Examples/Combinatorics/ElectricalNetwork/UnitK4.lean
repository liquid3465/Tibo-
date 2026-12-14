/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.CommuteTime
public import TauCeti.Combinatorics.ElectricalNetwork.EscapeProbability

/-!
# Resistance, escape probability and commute time on the unit complete graph on four vertices

The potential taking values `1` and `-1` at the two chosen vertices and `0` elsewhere sums to
zero. The outgoing current at each vertex is four times its potential, since the diagonal term
vanishes. This gives the resistance for any two distinct vertices without enumerating them.
The escape probability and commute time follow from the corresponding network identities.
-/

public section

open MeasureTheory

namespace TauCeti.Examples.ElectricalNetworkUnitK4

open ElectricalNetwork

/-- The complete graph on four vertices with unit conductances and no loops. -/
noncomputable def unitK4 : ElectricalNetwork (Fin 4) where
  cond i j := if i = j then 0 else 1
  symm i j := by simp [eq_comm]
  nonneg i j := by split <;> norm_num

/-- The conductance is one off the diagonal and zero on the diagonal. -/
theorem unitK4_cond (i j : Fin 4) : unitK4.cond i j = if i = j then 0 else 1 :=
  (rfl)

/-- Every pair of different vertices is joined by an edge in the unit complete graph. -/
theorem unitK4_preconnected : unitK4.graph.Preconnected := by
  intro i j
  by_cases h : i = j
  · subst j
    exact SimpleGraph.Reachable.refl _
  · exact (unitK4.graph_adj.mpr ⟨h, by simp [unitK4_cond, h]⟩).reachable

/-- Each vertex of the unit complete graph on four vertices has weight `3`. -/
theorem weight_unitK4 (i : Fin 4) : unitK4.weight i = 3 := by
  have h (j : Fin 4) : unitK4.cond i j = 1 - if i = j then 1 else 0 := by
    by_cases hij : i = j <;> simp [unitK4_cond, hij]
  norm_num [weight_def, h, Finset.sum_sub_distrib]

/-- The total weight counts each of the six edges twice. -/
theorem totalWeight_unitK4 : unitK4.totalWeight = 12 := by
  norm_num [totalWeight_def, weight_unitK4]

/-- Any two distinct vertices have effective resistance `1/2`. -/
theorem effResistance_unitK4 {a b : Fin 4} (hab : a ≠ b) :
    unitK4.effResistance a b = 1 / 2 := by
  let W : Fin 4 → ℝ := fun x => (if x = a then 1 else 0) - (if x = b then 1 else 0)
  have hsum : ∑ y, W y = 0 := by simp [W, Finset.sum_sub_distrib]
  have hout (x : Fin 4) : ∑ y, unitK4.cond x y * (W x - W y) = 4 * W x := by
    have heq (y : Fin 4) : unitK4.cond x y * (W x - W y) = W x - W y := by
      by_cases hxy : x = y <;> simp [unitK4_cond, hxy]
    simp_rw [heq]
    norm_num [Finset.sum_sub_distrib, hsum]
  have hW : ∀ x ∉ ({a, b} : Set (Fin 4)), unitK4.HarmonicAt W x := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rw [harmonicAt_def, ← neg_eq_zero, ← Finset.sum_neg_distrib]
    simp_rw [← mul_neg, neg_sub, hout]
    simp [W, hx.1, hx.2]
  rw [unitK4.effResistance_eq_div unitK4_preconnected hW (by norm_num [W, hab, hab.symm]),
    hout]
  norm_num [W, hab, hab.symm]

/-- From `a`, the probability of reaching `b` before the first return to `a` is `2/3`. -/
theorem escapeProb_unitK4 {a b : Fin 4} (hab : a ≠ b) : unitK4.escapeProb a b = 2 / 3 := by
  rw [escapeProb_eq unitK4_preconnected hab, weight_unitK4, effResistance_unitK4 hab]
  norm_num

/-- The mean travel times in the two directions between distinct vertices sum to `6`. -/
theorem commuteTime_unitK4 {a b : Fin 4} (hab : a ≠ b) :
    unitK4.walk.meanHittingTime (Measure.dirac a) {b} +
      unitK4.walk.meanHittingTime (Measure.dirac b) {a} = 6 := by
  rw [unitK4.meanHittingTime_add_meanHittingTime unitK4_preconnected, totalWeight_unitK4,
    effResistance_unitK4 hab]
  norm_num

end TauCeti.Examples.ElectricalNetworkUnitK4
