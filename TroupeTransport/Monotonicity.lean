import TroupeTransport.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity

open Filter Set
noncomputable section

namespace TroupeTransport

section Monotonicity

theorem sq_mul_deriv_strictMono
    (B : ℝ → ℝ) (R : ℝ)
    (hB'nn : ∀ u ∈ Ioo 0 R, 0 ≤ deriv B u)
    (hB'sm : StrictMonoOn (deriv B) (Ioo 0 R)) :
    StrictMonoOn (fun u => u ^ 2 * deriv B u) (Ioo 0 R) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha.1
  have hB'a_lt := hB'sm ha hb hab
  have hB'b_pos : 0 < deriv B b := lt_of_le_of_lt (hB'nn a ha) hB'a_lt
  have ha2_pos : 0 < a ^ 2 := by positivity
  have ha2_lt : a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith) hab
  calc a ^ 2 * deriv B a
      < a ^ 2 * deriv B b := mul_lt_mul_of_pos_left hB'a_lt ha2_pos
    _ < b ^ 2 * deriv B b := mul_lt_mul_of_pos_right ha2_lt hB'b_pos

end Monotonicity

section Uniqueness

theorem critical_point_unique
    (f : ℝ → ℝ) (R : ℝ)
    (hf : StrictMonoOn f (Ioo 0 R)) :
    Set.Subsingleton {τ ∈ Ioo 0 R | f τ = 1} := by
  intro a ⟨ha, hfa⟩ b ⟨hb, hfb⟩
  by_contra hab
  push_neg at hab
  rcases ne_iff_lt_or_gt.mp hab with h | h
  · exact absurd (hf ha hb h) (by linarith)
  · exact absurd (hf hb ha h) (by linarith)

theorem interior_critical_unique (B : ℝ → ℝ) (R : ℝ)
    (hB'nn : ∀ u ∈ Ioo 0 R, 0 ≤ deriv B u)
    (hB'sm : StrictMonoOn (deriv B) (Ioo 0 R)) :
    Set.Subsingleton {τ ∈ Ioo 0 R | τ ^ 2 * deriv B τ = 1} :=
  critical_point_unique _ R (sq_mul_deriv_strictMono B R hB'nn hB'sm)

end Uniqueness

end TroupeTransport
