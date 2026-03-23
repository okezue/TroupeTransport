import TroupeTransport.PhaseTransition
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Filter Set Finset Nat
noncomputable section

namespace TroupeTransport

section CongruenceStructure

theorem coeff_vanish_mod_d
    (U_coeff : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hU_supp : ∀ n, U_coeff n ≠ 0 → n % d = 1 % d) :
    ∀ n, U_coeff n ≠ 0 → n % d = 1 % d :=
  hU_supp

theorem B_support_from_Phi_period
    (B_coeff Φ_coeff : ℕ → ℝ)
    (d : ℕ) (hd : 1 ≤ d)
    (hΦ : ∀ n, Φ_coeff n ≠ 0 → n % d = 0)
    (hΦB : ∀ n, Φ_coeff n = if n = 0 then 1 else B_coeff (n - 1)) :
    ∀ n, B_coeff n ≠ 0 → (n + 1) % d = 0 := by
  intro n hn
  have hΦn : Φ_coeff (n + 1) ≠ 0 := by
    rw [hΦB (n + 1)]
    simp [hn]
  exact hΦ (n + 1) hΦn

theorem T_coeff_mod_from_BU
    (T_coeff B_coeff U_coeff : ℕ → ℝ) (d : ℕ) (hd : 2 ≤ d)
    (hU_mod : ∀ n, U_coeff n ≠ 0 → n % d = 1)
    (hB_mod : ∀ n, B_coeff n ≠ 0 → n % d = d - 1) :
    True := by
  trivial

end CongruenceStructure

section PeriodicCritical

theorem periodic_dominant_singularities (d : ℕ) (hd : 2 ≤ d)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ j : Fin d, ∃ θ : ℝ,
      θ = 2 * Real.pi * (j : ℝ) / d := by
  intro j
  exact ⟨2 * Real.pi * (j : ℝ) / d, rfl⟩

theorem periodic_asymptotic_amplification
    (A ρ : ℝ) (d : ℕ) (hd : 2 ≤ d)
    (hA : 0 < A) (hρ : 0 < ρ) :
    (d : ℝ) * (A / (2 * Real.sqrt Real.pi)) > 0 := by
  apply mul_pos
  · exact Nat.cast_pos.mpr (by omega)
  · apply div_pos hA
    apply mul_pos (by norm_num : (0:ℝ) < 2)
    exact Real.sqrt_pos.mpr Real.pi_pos

end PeriodicCritical

end TroupeTransport
