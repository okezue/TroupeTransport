import TroupeTransport.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

open PowerSeries Finset Nat Filter
noncomputable section

namespace TroupeTransport

section Prop31

theorem inverse_relation (B T U : ℝ → ℝ)
    (hT : ∀ z, T z = B (U z))
    (hU : ∀ z, z ≠ 0 → 1 - z * T z ≠ 0 → U z = z / (1 - z * T z)) :
    ∀ z, z ≠ 0 → 1 - z * T z ≠ 0 → 1 + U z * B (U z) ≠ 0 →
    psiR B (U z) = z := by
  intro z hz h1 _
  simp only [psiR]
  rw [(hT z).symm, hU z hz h1]
  field_simp
  ring

theorem U_eq_z_mul_Phi (B T U : ℝ → ℝ)
    (hT : ∀ z, T z = B (U z))
    (hU : ∀ z, z ≠ 0 → 1 - z * T z ≠ 0 → U z = z / (1 - z * T z)) :
    ∀ z, z ≠ 0 → 1 - z * T z ≠ 0 →
    U z = z * PhiR B (U z) := by
  intro z hz h1
  rw [PhiR, ← hT z, hU z hz h1]
  field_simp
  ring

end Prop31

section PsiDerivative

theorem psi_hasDerivAt (B : ℝ → ℝ)
    (u : ℝ) (hD : (1 : ℝ) + u * B u ≠ 0)
    (hB : HasDerivAt B (deriv B u) u) :
    HasDerivAt (psiR B)
      ((1 - u ^ 2 * deriv B u) / (1 + u * B u) ^ 2) u := by
  unfold psiR
  have hid : HasDerivAt id 1 u := hasDerivAt_id u
  have hmul := hid.mul hB
  simp only [id, one_mul] at hmul
  have hone : HasDerivAt (fun _ => (1:ℝ)) 0 u := hasDerivAt_const u 1
  have hden : HasDerivAt (fun x => 1 + x * B x) (0 + (B u + u * deriv B u)) u :=
    hone.fun_add hmul
  have hq := (hasDerivAt_id u).div hden hD
  simp only [id] at hq
  convert hq using 1
  field_simp
  ring

theorem psi_deriv_sign (B : ℝ → ℝ)
    (u : ℝ) (hD : (1 : ℝ) + u * B u ≠ 0)
    (hB : HasDerivAt B (deriv B u) u) :
    deriv (psiR B) u = (1 - u ^ 2 * deriv B u) / (1 + u * B u) ^ 2 :=
  (psi_hasDerivAt B u hD hB).deriv

end PsiDerivative

end TroupeTransport
