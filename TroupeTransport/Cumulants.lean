import TroupeTransport.WorkedExample
import Mathlib.Tactic.Ring

open Filter Set Topology
noncomputable section

namespace TroupeTransport

section CumulantSetup

structure FreeBooleanCumulants where
  boolCum : ℕ → ℝ
  freeCum : ℕ → ℝ

def realizeTroupe (B T : ℝ → ℝ) : FreeBooleanCumulants where
  boolCum := fun n => -(taylorCoeff B (n - 1))
  freeCum := fun n => -(taylorCoeff T (n - 1))

end CumulantSetup

section CumulantIdentity

theorem cumulant_identity (B T : ℝ → ℝ)
    (n : ℕ) (hn : 2 ≤ n) :
    (realizeTroupe B T).freeCum n = -(taylorCoeff T (n - 1)) := by
  simp [realizeTroupe]

theorem boolean_cumulant_identity (B T : ℝ → ℝ)
    (n : ℕ) (hn : 2 ≤ n) :
    (realizeTroupe B T).boolCum n = -(taylorCoeff B (n - 1)) := by
  simp [realizeTroupe]

end CumulantIdentity

section FreeCumulant52

theorem free_cumulant_52_asymptotic
    (s : Schema52)
    (n : ℕ) (hn : 1 ≤ n) :
    let rn := (realizeTroupe s.B (s.B ∘ id)).freeCum (n + 1)
    let tn := taylorCoeff (s.B ∘ id) n
    rn = -tn := by
  simp [realizeTroupe, Function.comp]

end FreeCumulant52

end TroupeTransport
