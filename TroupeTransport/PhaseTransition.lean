import TroupeTransport.Monotonicity
import TroupeTransport.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter Set Finset Nat Topology
noncomputable section

namespace TroupeTransport

section PhaseSetup

structure NonnegBranch where
  B : ℝ → ℝ
  R : ℝ
  hR : 0 < R
  hBcont : ContinuousOn B (Icc 0 R)
  hB0 : B 0 = 0
  hBd : DifferentiableOn ℝ B (Ioo 0 R)
  hB'nn : ∀ u ∈ Ioo 0 R, 0 ≤ deriv B u
  hB'cont : ContinuousOn (deriv B) (Icc 0 R)
  hB'sm : StrictMonoOn (deriv B) (Ioo 0 R)

def isInteriorCritical (nb : NonnegBranch) : Prop :=
  ∃ τ ∈ Ioo 0 nb.R, τ ^ 2 * deriv nb.B τ = 1

def isBoundarySubcritical (nb : NonnegBranch) : Prop :=
  nb.R ^ 2 * deriv nb.B nb.R < 1

end PhaseSetup

section CriticalRegime

theorem psi_vanishes_at_critical (B : ℝ → ℝ) (τ : ℝ)
    (hcrit : τ ^ 2 * deriv B τ = 1)
    (hD : 1 + τ * B τ ≠ 0)
    (hBd : HasDerivAt B (deriv B τ) τ) :
    deriv (psiR B) τ = 0 := by
  rw [psi_deriv_sign B τ hD hBd]
  have h1 : 1 - τ ^ 2 * deriv B τ = 0 := by linarith
  rw [h1, zero_div]

theorem psi_deriv_fun_hasDerivAt (B : ℝ → ℝ) (τ : ℝ)
    (hcrit : τ ^ 2 * deriv B τ = 1)
    (hτ : 0 < τ)
    (hD : 0 < 1 + τ * B τ)
    (hBd : HasDerivAt B (deriv B τ) τ)
    (hBdd : HasDerivAt (deriv B) (deriv (deriv B) τ) τ) :
    HasDerivAt (fun u => (1 - u ^ 2 * deriv B u) / (1 + u * B u) ^ 2)
      (-(2 / τ + τ ^ 2 * deriv (deriv B) τ) / (1 + τ * B τ) ^ 2) τ := by
  have hDne : (1 + τ * B τ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hD)
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hsq : HasDerivAt (fun u => u ^ 2) (2 * τ) τ := by
    have h := (hasDerivAt_id τ).pow 2; simp only [id] at h; convert h using 1; ring
  have hN := hsq.mul hBdd
  have hN1 := (hasDerivAt_const τ (1:ℝ)).fun_sub hN
  have hid' : HasDerivAt (fun u => u) 1 τ := hasDerivAt_id τ
  have hmul := hid'.mul hBd
  have hD1 := (hasDerivAt_const τ (1:ℝ)).fun_add hmul
  have hDsq := hD1.pow 2
  have hq := hN1.div hDsq hDne
  refine hq.congr_deriv ?_
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply, id]
  have hNval : 1 - τ ^ 2 * deriv B τ = 0 := by linarith
  have h2τ : 2 * τ * deriv B τ = 2 / τ := by field_simp; linarith
  rw [hNval, h2τ]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem psi_second_deriv (B : ℝ → ℝ) (τ : ℝ)
    (hcrit : τ ^ 2 * deriv B τ = 1)
    (hτ : 0 < τ)
    (hD : 0 < 1 + τ * B τ)
    (hBd : HasDerivAt B (deriv B τ) τ)
    (hBdd : HasDerivAt (deriv B) (deriv (deriv B) τ) τ) :
    HasDerivAt (deriv (psiR B))
      (-(2 / τ + τ ^ 2 * deriv (deriv B) τ) / (1 + τ * B τ) ^ 2) τ := by
  have h_simp : ∀ᶠ u in nhds τ, deriv (fun u => u / (1 + u * B u)) u = (1 + u * B u - u * (B u + u * deriv B u)) / (1 + u * B u)^2 := by
    have h_diff : ∀ᶠ u in nhds τ, DifferentiableAt ℝ B u ∧ DifferentiableAt ℝ (fun u => 1 + u * B u) u ∧ (1 + u * B u) ≠ 0 := by
      have h_diff_B : ∀ᶠ u in nhds τ, DifferentiableAt ℝ B u := by
        have hd : ∀ᶠ u in nhds τ, deriv B u ≠ 0 :=
          hBdd.continuousAt.eventually_ne (show deriv B τ ≠ 0 by aesop)
        filter_upwards [hd] with u hu using differentiableAt_of_deriv_ne_zero hu
      filter_upwards [h_diff_B, (ContinuousAt.preimage_mem_nhds (show ContinuousAt (fun u => 1 + u * B u) τ by exact ContinuousAt.add continuousAt_const <| ContinuousAt.mul continuousAt_id <| hBd.continuousAt) <| isOpen_ne.mem_nhds <| show (1 + τ * B τ) ≠ 0 by positivity)] with u hu₁ hu₂ using ⟨hu₁, DifferentiableAt.add (differentiableAt_const _) <| DifferentiableAt.mul differentiableAt_id hu₁, hu₂⟩
    have h_quot : ∀ᶠ u in nhds τ, deriv (fun u => u / (1 + u * B u)) u = (deriv (fun u => u) u * (1 + u * B u) - u * deriv (fun u => 1 + u * B u) u) / (1 + u * B u) ^ 2 := by
      filter_upwards [h_diff] with u hu using deriv_div (differentiableAt_id) hu.2.1 hu.2.2
    filter_upwards [h_quot, h_diff] with u hu₁ hu₂ using by rw [hu₁]; norm_num [hu₂.1, hu₂.2.1, hu₂.2.2, mul_comm u]
  convert HasDerivAt.congr_of_eventuallyEq _ h_simp using 1; ring
  convert HasDerivAt.add (HasDerivAt.neg (HasDerivAt.mul (HasDerivAt.mul (hasDerivAt_pow 2 τ) hBdd) (HasDerivAt.inv (HasDerivAt.add (HasDerivAt.add (hasDerivAt_const _ _) (HasDerivAt.mul (hasDerivAt_id' τ) hBd |> HasDerivAt.mul_const <| 2)) (HasDerivAt.mul (hasDerivAt_pow 2 τ) (hBd.pow 2))) _))) (HasDerivAt.inv (HasDerivAt.add (HasDerivAt.add (hasDerivAt_const _ _) (HasDerivAt.mul (hasDerivAt_id' τ) hBd |> HasDerivAt.mul_const <| 2)) (HasDerivAt.mul (hasDerivAt_pow 2 τ) (hBd.pow 2))) _) using 1 <;> norm_num [hD.ne', hτ.ne']; ring!
  · grind
  · nlinarith [mul_pos hτ hD]
  · nlinarith [sq_nonneg (τ * B τ)]

def criticalRho (B : ℝ → ℝ) (τ : ℝ) : ℝ :=
  psiR B τ

theorem criticalRho_eq (B : ℝ → ℝ) (τ : ℝ) :
    criticalRho B τ = τ / (1 + τ * B τ) := by
  simp [criticalRho, psiR]

def criticalA (B : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (1 / τ) * Real.sqrt (2 * (1 + τ * B τ) / (2 + τ ^ 3 * deriv (deriv B) τ))

end CriticalRegime

section SubcriticalRegime

def subcriticalRho (B : ℝ → ℝ) (R : ℝ) : ℝ :=
  psiR B R

def subcriticalLambda (B : ℝ → ℝ) (R : ℝ) : ℝ :=
  (1 + R * B R) / (1 - R ^ 2 * deriv B R)

theorem subcriticalRho_eq (B : ℝ → ℝ) (R : ℝ) :
    subcriticalRho B R = R / (1 + R * B R) := by
  simp [subcriticalRho, psiR]

theorem subcritical_lambda_pos (B : ℝ → ℝ) (R : ℝ)
    (hD : 0 < 1 + R * B R)
    (hsub : R ^ 2 * deriv B R < 1) :
    0 < subcriticalLambda B R := by
  unfold subcriticalLambda
  apply div_pos hD
  linarith

theorem subcritical_psi_pos_deriv (B : ℝ → ℝ) (R : ℝ)
    (hD : 1 + R * B R ≠ 0)
    (hsub : R ^ 2 * deriv B R < 1)
    (hBd : HasDerivAt B (deriv B R) R) :
    0 < deriv (psiR B) R := by
  rw [psi_deriv_sign B R hD hBd]
  apply _root_.div_pos
  · linarith
  · apply sq_pos_of_ne_zero; exact hD

theorem subcritical_linear_transport (B U : ℝ → ℝ) (R ρ : ℝ)
    (hψ : ∀ᶠ z in 𝓝 ρ, psiR B (U z) = z)
    (hUR : U ρ = R)
    (hUd : HasDerivAt U (1 / deriv (psiR B) R) ρ)
    (hD : deriv (psiR B) R ≠ 0) :
    HasDerivAt (fun z => 1 - U z / R)
      (-(1 / (R * deriv (psiR B) R))) ρ := by
  have h1 : HasDerivAt (fun z => U z / R) (1 / deriv (psiR B) R / R) ρ :=
    hUd.div_const R
  have h2 : HasDerivAt (fun z => 1 - U z / R) (0 - 1 / deriv (psiR B) R / R) ρ :=
    (hasDerivAt_const ρ 1).fun_sub h1
  convert h2 using 1
  field_simp
  ring

end SubcriticalRegime

section PhaseDichotomy

theorem phase_dichotomy_ivt (nb : NonnegBranch)
    (hg0 : (fun u => u ^ 2 * deriv nb.B u) 0 = 0)
    (hgcont : ContinuousOn (fun u => u ^ 2 * deriv nb.B u) (Icc 0 nb.R))
    (hgR : 1 < nb.R ^ 2 * deriv nb.B nb.R) :
    ∃ τ ∈ Ioo 0 nb.R, τ ^ 2 * deriv nb.B τ = 1 := by
  have h0R : (0 : ℝ) ≤ nb.R := le_of_lt nb.hR
  have h01 : (0 : ℝ) ≤ 1 := le_of_lt one_pos
  have hg0v : (fun u => u ^ 2 * deriv nb.B u) 0 ≤ 1 := by
    rw [hg0]; exact h01
  have hgRv : 1 ≤ (fun u => u ^ 2 * deriv nb.B u) nb.R := le_of_lt hgR
  have := intermediate_value_Icc h0R hgcont
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := this ⟨hg0v, hgRv⟩
  have hτ_pos : 0 < τ := by
    rcases eq_or_lt_of_le hτ_mem.1 with h | h
    · exfalso
      have : τ ^ 2 * deriv nb.B τ = 0 := by rw [← h]; ring
      linarith
    · exact h
  have hτ_lt : τ < nb.R := by
    rcases eq_or_lt_of_le hτ_mem.2 with h | h
    · exfalso; linarith [h ▸ hτ_eq]
    · exact h
  exact ⟨τ, ⟨hτ_pos, hτ_lt⟩, hτ_eq⟩

theorem phase_dichotomy (nb : NonnegBranch)
    (hgcont : ContinuousOn (fun u => u ^ 2 * deriv nb.B u) (Icc 0 nb.R)) :
    isInteriorCritical nb ∨
    isBoundarySubcritical nb ∨
    nb.R ^ 2 * deriv nb.B nb.R = 1 := by
  by_cases h1 : nb.R ^ 2 * deriv nb.B nb.R < 1
  · right; left; exact h1
  · by_cases h2 : nb.R ^ 2 * deriv nb.B nb.R = 1
    · right; right; exact h2
    · left
      push_neg at h1
      have h3 : 1 < nb.R ^ 2 * deriv nb.B nb.R := lt_of_le_of_ne h1 (Ne.symm h2)
      have hg0 : (fun u => u ^ 2 * deriv nb.B u) 0 = 0 := by simp
      exact phase_dichotomy_ivt nb hg0 hgcont h3

end PhaseDichotomy

end TroupeTransport
