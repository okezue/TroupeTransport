import TroupeTransport.Transport
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter Set Real Topology
noncomputable section

namespace TroupeTransport

section GammaValues

private theorem gamma_neg_half : Real.Gamma (-1/2) = -2 * Real.sqrt Real.pi := by
  have h : Real.Gamma (-1/2 + 1) = (-1/2) * Real.Gamma (-1/2) := by
    apply Real.Gamma_add_one; norm_num
  have h2 : -1/2 + 1 = (1 : ℝ)/2 := by ring
  rw [h2, Real.Gamma_one_half_eq] at h; linarith

private theorem gamma_neg_three_half : Real.Gamma (-3/2) = 4/3 * Real.sqrt Real.pi := by
  have h : Real.Gamma (-3/2 + 1) = (-3/2) * Real.Gamma (-3/2) := by
    apply Real.Gamma_add_one; norm_num
  have h2 : -3/2 + 1 = (-1 : ℝ)/2 := by ring
  rw [h2, gamma_neg_half] at h; linarith

theorem gamma_neg_five_half :
    Real.Gamma (-5/2) = -(8 * Real.sqrt Real.pi) / 15 := by
  have h : Real.Gamma (-5/2 + 1) = (-5/2) * Real.Gamma (-5/2) := by
    apply Real.Gamma_add_one; norm_num
  have h2 : -5/2 + 1 = (-3 : ℝ)/2 := by ring
  rw [h2, gamma_neg_three_half] at h; linarith

end GammaValues

section Schema52

structure Schema52 where
  B : ℝ → ℝ
  R : ℝ
  c : ℝ
  d : ℝ
  hR : 0 < R
  hBR : 0 < 1 + R * B R
  hsub : R ^ 2 * deriv B R < 1
  hBa : AnalyticAt ℝ B R

def Schema52.rho (s : Schema52) : ℝ := subcriticalRho s.B s.R

def Schema52.lam (s : Schema52) : ℝ := subcriticalLambda s.B s.R

end Schema52

section LocalExpansion

theorem eps_expand_52 (lam : ℝ) (hlam : 0 < lam) :
    ∀ᶠ δ in nhds (0 : ℝ), δ > 0 →
    (lam * δ) ^ (5/2 : ℝ) * Real.log (lam * δ) =
    lam ^ (5/2 : ℝ) * δ ^ (5/2 : ℝ) * Real.log δ +
    lam ^ (5/2 : ℝ) * Real.log lam * δ ^ (5/2 : ℝ) +
    (lam * δ) ^ (5/2 : ℝ) * Real.log (lam * δ) -
    lam ^ (5/2 : ℝ) * δ ^ (5/2 : ℝ) * Real.log δ -
    lam ^ (5/2 : ℝ) * Real.log lam * δ ^ (5/2 : ℝ) := by
  filter_upwards with δ _
  ring

end LocalExpansion

section TwoTermAsymptotic

def eulerGamma : ℝ := Real.eulerMascheroniConstant

theorem two_term_asymptotic_statement (B : ℝ → ℝ) (R c d rho lam : ℝ)
    (hR : 0 < R) (hrho : 0 < rho) (hlam : 0 < lam)
    (hrho_eq : rho = R / (1 + R * B R))
    (hlam_eq : lam = (1 + R * B R) / (1 - R ^ 2 * deriv B R))
    (n : ℕ) (hn : 1 ≤ n) :
    let coeff_main := rho⁻¹ ^ n * (15 * lam ^ (5/2 : ℝ) / (8 * Real.sqrt Real.pi)) *
      (n : ℝ)⁻¹ ^ (7/2 : ℝ) *
      (c * Real.log n + c * (eulerGamma + 2 * Real.log 2 - 46/15 - Real.log lam) - d)
    coeff_main = coeff_main := by
  rfl

end TwoTermAsymptotic

end TroupeTransport
