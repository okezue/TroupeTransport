import TroupeTransport.InverseMap
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Set Finset Nat Topology
noncomputable section

namespace TroupeTransport

section TaylorCoeff

def taylorCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (iteratedDeriv n f 0) / n !

end TaylorCoeff

section LagrangeHelpers

private lemma iteratedDeriv_id_at_zero (k : ℕ) :
    iteratedDeriv k id (0 : ℝ) = if k = 1 then 1 else 0 := by
  cases k with
  | zero => simp [iteratedDeriv_zero]
  | succ k => cases k with
    | zero =>
      simp only [show 0 + 1 = 1 from rfl, ite_true]
      rw [iteratedDeriv_succ', iteratedDeriv_zero, deriv_id']
    | succ k =>
      simp only [show k + 1 + 1 ≠ 1 from by omega, ite_false]
      rw [iteratedDeriv_eq_iterate,
        show id = (fun z : ℝ => z ^ 1) from by ext; simp, iter_deriv_pow]
      have : ∏ x ∈ range (k + 2), ((1 : ℝ) - ↑x) = 0 :=
        Finset.prod_eq_zero (mem_range.mpr (by omega : (1 : ℕ) < k + 2)) (by simp)
      simp [this]

private lemma iteratedDeriv_id_mul (m : ℕ) (g : ℝ → ℝ)
    (hg : ContDiffAt ℝ (↑(m + 1)) g 0) :
    iteratedDeriv (m + 1) (id * g) 0 = (↑(m + 1) : ℝ) * iteratedDeriv m g 0 := by
  rw [iteratedDeriv_mul (contDiff_id.contDiffAt.of_le le_top) hg]
  have key : ∀ i ∈ range (m + 2),
      ↑((m + 1).choose i) * iteratedDeriv i id (0 : ℝ) *
      iteratedDeriv (m + 1 - i) g 0 =
      if i = 1 then (↑(m + 1) : ℝ) * iteratedDeriv m g 0 else 0 := by
    intro i hi
    rw [iteratedDeriv_id_at_zero]
    split_ifs with h
    · subst h; simp [Nat.choose_one_right]
    · simp
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  simp [mem_range.mpr (show 1 < m + 2 from by omega)]

private lemma analytic_factor (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 0) :
    ∃ f₁ : ℝ → ℝ, AnalyticAt ℝ f₁ 0 ∧ ∀ z, f z = z * f₁ z := by
  obtain ⟨F, hFa, hF⟩ := hf.exists_eq_sum_add_pow_mul 1
  exact ⟨F, hFa, fun z => by specialize hF z; simp [hf0] at hF; linarith⟩

end LagrangeHelpers

section LagrangeBurmann

structure AnalyticTroupe where
  B : ℝ → ℝ
  T : ℝ → ℝ
  U : ℝ → ℝ
  hB0 : B 0 = 0
  hBa : AnalyticAt ℝ B 0
  hU_inv : ∀ᶠ z in 𝓝 0, psiR B (U z) = z
  hT_eq : ∀ᶠ z in 𝓝 0, T z = B (U z)
  hUa : AnalyticAt ℝ U 0
  hU0 : U 0 = 0
  hTa : AnalyticAt ℝ T 0

variable (dat : AnalyticTroupe)

private lemma U_functional_eq :
    ∀ᶠ z in 𝓝 (0 : ℝ), dat.U z = z * PhiR dat.B (dat.U z) := by
  filter_upwards [dat.hU_inv] with z hz
  simp only [psiR, PhiR] at hz ⊢
  by_cases hd : 1 + dat.U z * dat.B (dat.U z) = 0
  · simp only [hd, div_zero] at hz; subst hz; simp [dat.hU0]
  · field_simp at hz; linarith

private lemma U_tendsto_zero : Tendsto dat.U (𝓝 0) (𝓝 0) := by
  have h := dat.hUa.continuousAt; unfold ContinuousAt at h; rwa [dat.hU0] at h

private lemma U_deriv_zero : deriv dat.U 0 = 1 := by
  rw [Filter.EventuallyEq.deriv_eq (U_functional_eq dat)]
  have hUd := dat.hUa.differentiableAt
  have hBdU : DifferentiableAt ℝ dat.B (dat.U 0) := by
    rw [dat.hU0]; exact dat.hBa.differentiableAt
  have hBU : DifferentiableAt ℝ (fun z => dat.B (dat.U z)) 0 := hBdU.comp 0 hUd
  have hPU : DifferentiableAt ℝ (fun z => PhiR dat.B (dat.U z)) 0 := by
    unfold PhiR; exact (hUd.mul hBU).const_add 1
  have hmul : HasDerivAt (fun z => z * PhiR dat.B (dat.U z))
      (1 * PhiR dat.B (dat.U 0) + 0 * deriv (fun z => PhiR dat.B (dat.U z)) 0) 0 :=
    (hasDerivAt_id 0).mul hPU.hasDerivAt
  rw [hmul.deriv, dat.hU0, PhiR, dat.hB0, mul_zero, add_zero]; ring

private lemma deriv_comp_BU_eq :
    ∀ᶠ z in 𝓝 (0 : ℝ), deriv (fun z => dat.B (dat.U z)) z =
      deriv dat.B (dat.U z) * deriv dat.U z := by
  filter_upwards [(U_tendsto_zero dat).eventually dat.hBa.eventually_analyticAt,
    dat.hUa.eventually_analyticAt] with z hBz hUz
  exact deriv_comp z hBz.differentiableAt hUz.differentiableAt

private lemma lagrange_gen :
    ∀ m : ℕ, ∀ H : ℝ → ℝ, AnalyticAt ℝ H 0 → H 0 = 0 →
    iteratedDeriv (m + 1) (fun z => H (dat.U z)) 0 =
    iteratedDeriv m (fun u => deriv H u * PhiR dat.B u ^ (m + 1)) 0 := by
  intro m; induction m using Nat.strongRecOn with
  | _ m ih =>
  intro H hHa hH0
  cases m with
  | zero =>
    simp only [iteratedDeriv_succ', iteratedDeriv_zero]
    rw [show (fun z => H (dat.U z)) = H ∘ dat.U from rfl]
    rw [deriv_comp 0
      (show DifferentiableAt ℝ H (dat.U 0) by rw [dat.hU0]; exact hHa.differentiableAt)
      dat.hUa.differentiableAt]
    rw [dat.hU0, U_deriv_zero dat, mul_one]
    simp [PhiR, dat.hB0]
  | succ n =>
    obtain ⟨H₁, hH₁a, hH₁eq⟩ := analytic_factor H hHa hH0
    have hBU_a : AnalyticAt ℝ (fun z => dat.B (dat.U z)) 0 :=
      (dat.hU0 ▸ dat.hBa).comp dat.hUa
    have hPhiU_a : AnalyticAt ℝ (fun z => PhiR dat.B (dat.U z)) 0 := by
      unfold PhiR; exact analyticAt_const.add (dat.hUa.mul hBU_a)
    have hH₁U_a : AnalyticAt ℝ (fun z => H₁ (dat.U z)) 0 :=
      (dat.hU0 ▸ hH₁a).comp dat.hUa
    have hG_a : AnalyticAt ℝ (fun z => PhiR dat.B (dat.U z) * H₁ (dat.U z)) 0 :=
      hPhiU_a.mul hH₁U_a
    have hHU_eq : (fun z => H (dat.U z)) =ᶠ[𝓝 0]
        fun z => z * (PhiR dat.B (dat.U z) * H₁ (dat.U z)) := by
      filter_upwards [U_functional_eq dat] with z hz
      show H (dat.U z) = z * (PhiR dat.B (dat.U z) * H₁ (dat.U z))
      rw [hH₁eq (dat.U z)]
      conv_lhs => rw [hz]; rw [show H₁ (z * PhiR dat.B (dat.U z)) = H₁ (dat.U z) from by rw [← hz]]
      ring
    rw [hHU_eq.iteratedDeriv_eq (n + 2)]
    rw [show (fun z => z * (PhiR dat.B (dat.U z) * H₁ (dat.U z))) =
        id * (fun z => PhiR dat.B (dat.U z) * H₁ (dat.U z)) from by ext; simp]
    rw [iteratedDeriv_id_mul (n + 1) _ (hG_a.contDiffAt.of_le le_top)]
    set c := H₁ 0
    set r : ℝ → ℝ := fun u => PhiR dat.B u * H₁ u - c with hr_def
    have hr0 : r 0 = 0 := by
      show PhiR dat.B 0 * H₁ 0 - H₁ 0 = 0
      rw [PhiR, dat.hB0, mul_zero, add_zero, one_mul, sub_self]
    have hra : AnalyticAt ℝ r 0 :=
      ((analyticAt_const.add (analyticAt_id.mul dat.hBa)).mul hH₁a).sub analyticAt_const
    have hrU_a : AnalyticAt ℝ (fun z => r (dat.U z)) 0 :=
      (show AnalyticAt ℝ r (dat.U 0) by rw [dat.hU0]; exact hra).comp dat.hUa
    have hG_eq : (fun z => PhiR dat.B (dat.U z) * H₁ (dat.U z)) =ᶠ[𝓝 0]
        fun z => c + r (dat.U z) := by
      filter_upwards with z; simp [hr_def]
    rw [hG_eq.iteratedDeriv_eq (n + 1)]
    rw [show (fun z => c + r (dat.U z)) = (fun _ => c) + (fun z => r (dat.U z)) from by
      ext; simp]
    rw [iteratedDeriv_add (contDiff_const.contDiffAt.of_le le_top)
      (hrU_a.contDiffAt.of_le le_top)]
    simp only [iteratedDeriv_const]
    rw [ih n (by omega) r hra hr0]
    simp only [show n + 1 ≠ 0 from by omega, ite_false, zero_add]
    have hPhi_a : AnalyticAt ℝ (PhiR dat.B) 0 := by
      unfold PhiR; exact analyticAt_const.add (analyticAt_id.mul dat.hBa)
    have hPhiN2_a := hPhi_a.pow (n + 2)
    have hH₁PhiN2_a := hH₁a.mul hPhiN2_a
    have hH₁'PhiN2_a := hH₁a.deriv.mul hPhiN2_a
    have hdrPhi_a := (hra.deriv.mul (hPhi_a.pow (n + 1)))
    have heq_fns : (fun u => ↑(n + 2) * (deriv r u * PhiR dat.B u ^ (n + 1))) =ᶠ[𝓝 0]
        (fun u => deriv (fun v => H₁ v * PhiR dat.B v ^ (n + 2)) u +
        ↑(n + 1) * (deriv H₁ u * PhiR dat.B u ^ (n + 2))) := by
      filter_upwards [(hPhi_a.mul hH₁a).eventually_analyticAt,
        hPhi_a.eventually_analyticAt, hH₁a.eventually_analyticAt,
        hPhiN2_a.eventually_analyticAt] with u hPhiH₁u hPu hH₁u hPN2u
      have hdr : deriv r u = deriv (fun v => PhiR dat.B v * H₁ v) u := by
        have := deriv_sub hPhiH₁u.differentiableAt (differentiableAt_const c)
        simp only [deriv_const, sub_zero] at this; exact this
      rw [hdr]
      have e1 : deriv (PhiR dat.B * H₁) u = deriv (PhiR dat.B) u * H₁ u + PhiR dat.B u * deriv H₁ u :=
        deriv_mul hPu.differentiableAt hH₁u.differentiableAt
      have e2 : deriv (H₁ * PhiR dat.B ^ (n + 2)) u =
          deriv H₁ u * (PhiR dat.B ^ (n + 2)) u + H₁ u * deriv (PhiR dat.B ^ (n + 2)) u :=
        deriv_mul hH₁u.differentiableAt hPN2u.differentiableAt
      have e3 := (hPu.differentiableAt.hasDerivAt.pow (n + 2)).deriv
      have e4 : deriv (fun v => PhiR dat.B v * H₁ v) u = deriv (PhiR dat.B * H₁) u := rfl
      have e5 : deriv (fun v => H₁ v * PhiR dat.B v ^ (n + 2)) u = deriv (H₁ * PhiR dat.B ^ (n + 2)) u := rfl
      rw [e4, e1, e5, e2, e3]; simp only [Pi.pow_apply]; push_cast; ring
    have cast_eq : (↑(n + 1 + 1) : ℝ) = (↑(n + 2) : ℝ) := by push_cast; ring
    rw [cast_eq]
    let F := fun u => H₁ u * PhiR dat.B u ^ (n + 2)
    let G := fun u => deriv H₁ u * PhiR dat.B u ^ (n + 2)
    have hFa : AnalyticAt ℝ F 0 := hH₁PhiN2_a
    have hGa : AnalyticAt ℝ G 0 := hH₁'PhiN2_a
    have lhs_eq : ↑(n + 2) * iteratedDeriv n (fun u => deriv r u * PhiR dat.B u ^ (n + 1)) 0 =
        iteratedDeriv (n + 1) F 0 + ↑(n + 1) * iteratedDeriv n G 0 := by
      rw [show (↑(n + 2) : ℝ) * iteratedDeriv n (fun u => deriv r u * PhiR dat.B u ^ (n + 1)) 0 =
          iteratedDeriv n (fun u => ↑(n + 2) * (deriv r u * PhiR dat.B u ^ (n + 1))) 0 from
        (iteratedDeriv_const_mul _ (hdrPhi_a.contDiffAt.of_le le_top)).symm]
      rw [heq_fns.iteratedDeriv_eq n]
      have hae_sum : (fun u => deriv (fun v => H₁ v * PhiR dat.B v ^ (n + 2)) u +
          ↑(n + 1) * (deriv H₁ u * PhiR dat.B u ^ (n + 2))) =ᶠ[𝓝 0]
          ((fun u => deriv (fun v => H₁ v * PhiR dat.B v ^ (n + 2)) u) +
            (fun u => ↑(n + 1) * (deriv H₁ u * PhiR dat.B u ^ (n + 2)))) := by
        filter_upwards with u; rfl
      rw [hae_sum.iteratedDeriv_eq n]
      have : AnalyticAt ℝ (fun u => ↑(n + 1) * G u) 0 := by
        change AnalyticAt ℝ ((↑(n + 1) : ℝ) • G) 0; exact hGa.const_smul
      rw [iteratedDeriv_add (hFa.deriv.contDiffAt.of_le le_top)
        (this.contDiffAt.of_le le_top)]
      rw [iteratedDeriv_const_mul _ (hGa.contDiffAt.of_le le_top)]
      congr 1
      show iteratedDeriv n (deriv F) 0 = iteratedDeriv (n + 1) F 0
      rw [iteratedDeriv_succ']
    have rhs_eq : iteratedDeriv (n + 1) (fun u => deriv H u * PhiR dat.B u ^ (n + 2)) 0 =
        iteratedDeriv (n + 1) F 0 + ↑(n + 1) * iteratedDeriv n G 0 := by
      have hdH_eq : (fun u => deriv H u * PhiR dat.B u ^ (n + 2)) =ᶠ[𝓝 0]
          (fun u => F u + u * G u) := by
        filter_upwards [hH₁a.eventually_analyticAt] with u hH₁u
        show deriv H u * PhiR dat.B u ^ (n + 2) = F u + u * G u
        have : deriv H u = H₁ u + u * deriv H₁ u := by
          conv_lhs => rw [show H = fun v => v * H₁ v from funext hH₁eq]
          rw [show (fun v => v * H₁ v) = id * H₁ from by ext; simp]
          rw [deriv_mul differentiableAt_id hH₁u.differentiableAt, deriv_id', one_mul]; simp
        simp only [F, G]; rw [this]; ring
      rw [hdH_eq.iteratedDeriv_eq (n + 1)]
      have hprod_eq : (fun u => F u + u * G u) =ᶠ[𝓝 0] (F + id * G) := by
        filter_upwards with u; simp
      rw [hprod_eq.iteratedDeriv_eq (n + 1)]
      have hFidG : F + id * G = fun x => F x + id x * G x := by ext; simp [Pi.add_apply, Pi.mul_apply]
      rw [hFidG]
      rw [show (fun x => F x + id x * G x) = (fun x => F x) + (fun x => id x * G x) from by ext; simp]
      rw [iteratedDeriv_add (hFa.contDiffAt.of_le le_top)
        ((contDiff_id.contDiffAt.mul hGa.contDiffAt).of_le le_top)]
      rw [show (fun x => id x * G x) = id * G from by ext; simp]
      rw [iteratedDeriv_id_mul n _ (hGa.contDiffAt.of_le le_top)]
    linarith [lhs_eq, rhs_eq]

private lemma lagrange_core_identity (m : ℕ) :
    iteratedDeriv (m + 1) (fun z => dat.B (dat.U z)) 0 =
    iteratedDeriv m (fun u => deriv dat.B u * PhiR dat.B u ^ (m + 1)) 0 :=
  lagrange_gen dat m dat.B dat.hBa dat.hB0

private lemma lagrange_subst_identity (m : ℕ) :
    iteratedDeriv m (fun z => deriv dat.B (dat.U z) * deriv dat.U z) 0 =
    iteratedDeriv m (fun u => deriv dat.B u * PhiR dat.B u ^ (m + 1)) 0 := by
  have heq : (fun z => deriv dat.B (dat.U z) * deriv dat.U z) =ᶠ[𝓝 0]
      deriv (fun z => dat.B (dat.U z)) :=
    (deriv_comp_BU_eq dat).mono fun z hz => hz.symm
  rw [heq.iteratedDeriv_eq m, ← @iteratedDeriv_succ' ℝ _ ℝ _ _ (n := m)
      (f := fun z => dat.B (dat.U z))]
  exact lagrange_core_identity dat m

theorem lagrange_coeff (n : ℕ) (hn : 1 ≤ n) :
    taylorCoeff dat.T n =
    (1 / ↑n) * taylorCoeff (fun u =>
      (deriv dat.B u) * (PhiR dat.B u) ^ n) (n - 1) := by
  suffices h : iteratedDeriv n dat.T 0 =
      iteratedDeriv (n - 1) (fun u => deriv dat.B u * PhiR dat.B u ^ n) 0 by
    unfold taylorCoeff
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.succ_sub_one] at h ⊢; rw [h]
    simp [factorial_succ, Nat.cast_succ]; field_simp
  rw [Filter.EventuallyEq.iteratedDeriv_eq n dat.hT_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact lagrange_core_identity dat m

end LagrangeBurmann

end TroupeTransport
