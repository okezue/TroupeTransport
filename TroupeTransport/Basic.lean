import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Real.Basic

open PowerSeries Finset Nat Filter
noncomputable section

namespace TroupeTransport

section FPS

variable {R : Type*} [CommRing R]

def Phi (B : R⟦X⟧) : R⟦X⟧ := 1 + PowerSeries.X * B

theorem Phi_constantCoeff (B : R⟦X⟧) :
    (constantCoeff : R⟦X⟧ →+* R) (Phi B) = 1 := by
  simp [Phi, map_add, map_mul, constantCoeff_X, zero_mul, add_zero, map_one]

theorem Phi_coeff_zero (B : R⟦X⟧) :
    (coeff 0 : R⟦X⟧ →ₗ[R] R) (Phi B) = 1 := by
  simp [Phi]

end FPS

section RealFunctions

def psiR (B : ℝ → ℝ) (u : ℝ) : ℝ := u / (1 + u * B u)

def PhiR (B : ℝ → ℝ) (u : ℝ) : ℝ := 1 + u * B u

theorem psiR_eq (B : ℝ → ℝ) (u : ℝ) :
    psiR B u = u / PhiR B u := by
  simp [psiR, PhiR]

theorem psiR_zero (B : ℝ → ℝ) : psiR B 0 = 0 := by
  simp [psiR]

end RealFunctions

end TroupeTransport
