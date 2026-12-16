import Target
import Mathlib.Tactic

open Finset

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro N T hT L hL p hp hcap x y hxy hscore
  have hp0 : ∀ z, 0 ≤ p z := fun z => (hp.1 z).1
  have key : ∀ V : Fin N → Prop, ramseyWeightOf p V = ∑ z, if V z then p z else 0 := by
    intro V
    rw [ramseyWeightOf, Finset.sum_filter]
  have hin : ∀ w, ∑ z, (if T z w then p z else 0) =
      ∑ z, p z - ∑ z, (if T w z then p z else 0) - p w := by
    intro w
    have e : ∀ z, (if T z w then p z else 0) =
        p z - (if T w z then p z else 0) - (if z = w then p z else 0) := by
      intro z
      by_cases hzw : z = w
      · subst hzw
        simp [hT.1 z]
      · have h := hT.2 z w hzw
        by_cases h1 : T z w <;> by_cases h2 : T w z <;> simp_all
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp
  have hdist : ramseyDistance T p x y = 2 * ramseyWeightOf p (fun z => T x z ∧ T z y) +
      2 * (if T x y then p y else 0) + (∑ z, (if T y z then p z else 0) -
        ∑ z, (if T x z then p z else 0)) := by
    have d1 : ramseyDistance T p x y =
        ∑ z, (if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then p z else 0) := by
      rw [ramseyDistance, key]
      exact Finset.sum_congr rfl fun z _ => by congr
    have d2 : ramseyWeightOf p (fun z => T x z ∧ T z y) =
        ∑ z, (if T x z ∧ T z y then p z else 0) := by
      rw [key]
      exact Finset.sum_congr rfl fun z _ => by congr
    rw [d1, d2]
    have e : ∀ z, (if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then p z else 0) =
        2 * (if T x z ∧ T z y then p z else 0) + 2 * (if z = y then (if T x y then p y else 0) else 0) +
          ((if T y z then p z else 0) - (if T x z then p z else 0)) := by
      intro z
      by_cases hzy : z = y
      · subst hzy
        have h := hT.1 z
        by_cases h1 : T x z <;> simp [h, h1]
        ring
      · have h := hT.2 z y hzy
        by_cases h1 : T z y <;> by_cases h2 : T y z <;> by_cases h3 : T x z <;> simp_all
        all_goals ring
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  have hs : ∀ w, ramseyScore T p w = 2 * ∑ z, (if T w z then p z else 0) - 1 + p w := by
    intro w
    rw [ramseyScore, key, key, hin, hp.2]
    ring
  rw [hs, hs] at hscore
  have hpy : (if T x y then p y else 0) ≤ p y := by
    split_ifs
    · exact le_rfl
    · exact hp0 y
  have h1 := hcap x
  have h2 := hcap y
  have e3 : 2 / L = 2 * (1 / L) := by ring
  rw [hdist, e3]
  linarith
