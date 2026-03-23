import TroupeTransport.PhaseTransition
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

open Filter Set Asymptotics Topology
noncomputable section

namespace TroupeTransport

section SingularExpansion

structure ExpLogTerm where
  c : ℝ
  alpha : ℝ
  k : ℕ
  halpha : 0 < alpha

def evalExpLogTerm (t : ExpLogTerm) (eps : ℝ) : ℝ :=
  t.c * eps ^ t.alpha * (Real.log eps) ^ t.k

end SingularExpansion

section LinearizationLemma

theorem linearization_deriv (U : ℝ → ℝ) (R rho lam : ℝ)
    (hR : R ≠ 0)
    (hUd : HasDerivAt U (R * lam / rho) rho) :
    HasDerivAt (fun z => 1 - U z / R) (-lam / rho) rho := by
  have h1 := HasDerivAt.div_const hUd R
  have h2 := (hasDerivAt_const rho (1:ℝ)).fun_sub h1
  convert h2 using 1; field_simp; ring

theorem eps_tends_to_zero (U : ℝ → ℝ) (R rho : ℝ)
    (hR : R ≠ 0) (hUR : U rho = R)
    (hUc : ContinuousAt U rho) :
    Tendsto (fun z => 1 - U z / R) (nhds rho) (nhds 0) := by
  have h1 : Tendsto (fun z => U z / R) (nhds rho) (nhds (U rho / R)) :=
    hUc.tendsto.div_const R
  rw [hUR] at h1
  have h2 : Tendsto (fun z => 1 - U z / R) (nhds rho) (nhds (1 - R / R)) :=
    tendsto_const_nhds.sub h1
  rw [div_self hR, sub_self] at h2
  exact h2

end LinearizationLemma

section Pullback

theorem singularity_pullback (B U : ℝ → ℝ) (R rho : ℝ)
    (hUR : U rho = R) (hUc : ContinuousAt U rho)
    (c alpha : ℝ) (k : ℕ)
    (hBsing : ∀ᶠ u in nhds R,
      |B u - B R - c * (1 - u / R) ^ alpha * (Real.log (1 - u / R)) ^ k| ≤
      |1 - u / R| ^ (alpha + 1) * |Real.log (1 - u / R)| ^ (k + 1)) :
    ∀ᶠ z in nhds rho,
      |B (U z) - B R - c * (1 - U z / R) ^ alpha *
        (Real.log (1 - U z / R)) ^ k| ≤
      |1 - U z / R| ^ (alpha + 1) * |Real.log (1 - U z / R)| ^ (k + 1) :=
  (by rw [← hUR]; exact hUc : Tendsto U (nhds rho) (nhds R)).eventually hBsing

theorem pullback_IsBigO {f g : ℝ → ℝ} {h : ℝ → ℝ} {a b : ℝ}
    (hga : g a = b) (hgc : ContinuousAt g a)
    (hf : IsBigO (nhds b) f h) :
    IsBigO (nhds a) (f ∘ g) (h ∘ g) :=
  hf.comp_tendsto (by rw [← hga]; exact hgc)

end Pullback

section TransportTheorem

private lemma linearization_bound (U : ℝ → ℝ) (R rho lam : ℝ)
    (hR : 0 < R) (hrho : 0 < rho) (hlam : 0 < lam)
    (hUR : U rho = R) (hUd : HasDerivAt U (R * lam / rho) rho)
    (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ z in nhdsWithin rho (Iio rho),
      |1 - U z / R - lam * (1 - z / rho)| ≤ eta * (1 - z / rho) := by
  have hRne : R ≠ 0 := ne_of_gt hR
  have hrhone : rho ≠ 0 := ne_of_gt hrho
  have hfd : HasDerivAt (fun z => 1 - U z / R) (-lam / rho) rho := by
    have h1 := hUd.div_const R; have h2 := (hasDerivAt_const rho (1:ℝ)).fun_sub h1
    convert h2 using 1; field_simp; ring
  have hf0 : (fun z => 1 - U z / R) rho = 0 := by
    show 1 - U rho / R = 0; rw [hUR, div_self hRne, sub_self]
  rw [hasDerivAt_iff_isLittleO] at hfd
  have holo := (hfd.bound (div_pos heta hrho)).filter_mono
    (nhdsWithin_le_nhds (s := Iio rho))
  filter_upwards [holo, self_mem_nhdsWithin] with z hz hzlt
  have hzlt' : z < rho := mem_Iio.mp hzlt
  simp only [Real.norm_eq_abs, smul_eq_mul, hf0, sub_zero] at hz
  suffices h : 1 - U z / R - (z - rho) * (-lam / rho) =
      1 - U z / R - lam * (1 - z / rho) by
    rw [h] at hz
    calc |1 - U z / R - lam * (1 - z / rho)|
        ≤ eta / rho * |z - rho| := hz
      _ = eta / rho * (rho - z) := by
          congr 1; rw [abs_of_neg (by linarith : z - rho < 0)]; ring
      _ = eta * ((rho - z) / rho) := by ring
      _ = eta * (1 - z / rho) := by congr 1; field_simp
  · field_simp; ring

private lemma eps_pos_of_deriv (U : ℝ → ℝ) (R rho lam : ℝ)
    (hR : 0 < R) (hrho : 0 < rho) (hlam : 0 < lam)
    (hUR : U rho = R) (hUd : HasDerivAt U (R * lam / rho) rho) :
    ∀ᶠ z in nhdsWithin rho (Iio rho), U z < R := by
  have hRne : R ≠ 0 := ne_of_gt hR
  set f := fun z => 1 - U z / R
  have hfd : HasDerivAt f (-lam / rho) rho := by
    have h1 := hUd.div_const R; have h2 := (hasDerivAt_const rho (1:ℝ)).fun_sub h1
    convert h2 using 1; field_simp; ring
  have hf0 : f rho = 0 := by show 1 - U rho / R = 0; rw [hUR, div_self hRne, sub_self]
  have hd_neg : deriv f rho < 0 := by
    rw [hfd.deriv]; exact div_neg_of_neg_of_pos (by linarith) hrho
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg hd_neg hf0
  filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzlt
  have hzlt' : z < rho := mem_Iio.mp hzlt
  have h1 := sign_eq_one_iff.mp (by rw [hz, sign_pos (by linarith)] : SignType.sign (f z) = 1)
  exact (div_lt_one hR).mp (by linarith : U z / R < 1)

set_option maxHeartbeats 12800000 in
theorem exp_log_transport
    (B U : ℝ → ℝ) (R rho lam : ℝ)
    (hR : 0 < R) (hrho : 0 < rho) (hlam : 0 < lam)
    (hUR : U rho = R) (hUc : ContinuousAt U rho)
    (hUd : HasDerivAt U (R * lam / rho) rho)
    (hUquad : ∀ᶠ z in nhdsWithin rho (Iio rho),
      |1 - U z / R - lam * (1 - z / rho)| ≤ (1 - z / rho) ^ 2 * (1 / R))
    (c alpha : ℝ) (k : ℕ) (halpha : 0 < alpha)
    (hBsing : ∀ᶠ u in nhdsWithin R (Iio R),
      |B u - B R - c * (1 - u / R) ^ alpha * (Real.log (1 - u / R)) ^ k| ≤
      (1 - u / R) ^ (alpha + 1) * |Real.log (1 - u / R)| ^ (k + 1)) :
    ∀ᶠ z in nhdsWithin rho (Iio rho),
      |B (U z) - B R - c * (lam * (1 - z / rho)) ^ alpha *
        (Real.log (lam * (1 - z / rho))) ^ k| ≤
      (1 - z / rho) ^ (alpha + 1) * |Real.log (1 - z / rho)| ^ (k + 1) *
        (|c| * (lam ^ alpha + 1) / R + lam ^ (alpha + 1) + 1) := by
  have hRne : R ≠ 0 := ne_of_gt hR
  have hU_lt := eps_pos_of_deriv U R rho lam hR hrho hlam hUR hUd
  have hU_tendsto : Tendsto U (nhdsWithin rho (Iio rho)) (nhdsWithin R (Iio R)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hUR ▸ hUc.tendsto).mono_left nhdsWithin_le_nhds)
      (hU_lt.mono fun z hz => mem_Iio.mpr hz)
  have h_pull := hU_tendsto.eventually hBsing
  have h_lin := linearization_bound U R rho lam hR hrho hlam hUR hUd (lam/2) (by positivity)
  have h_dpos : ∀ᶠ z in nhdsWithin rho (Iio rho), 0 < 1 - z / rho :=
    Eventually.mono self_mem_nhdsWithin fun z hz =>
      sub_pos.mpr ((div_lt_one hrho).mpr (mem_Iio.mp hz))
  have h_ratio_bound : ∀ᶠ z in nhdsWithin rho (Iio rho),
      (1 - U z / R) ^ (alpha + 1) * |Real.log (1 - U z / R)| ^ (k + 1) ≤
      (lam ^ (alpha + 1) + 1) *
        ((1 - z / rho) ^ (alpha + 1) * |Real.log (1 - z / rho)| ^ (k + 1)) := by
    set l := nhdsWithin rho (Iio rho)
    have hrhone : rho ≠ 0 := ne_of_gt hrho
    have heps_pos : ∀ᶠ z in l, 0 < 1 - U z / R :=
      hU_lt.mono fun z hz => sub_pos.mpr ((div_lt_one hR).mpr hz)
    have hdel_lt1 : ∀ᶠ z in l, 1 - z / rho < 1 := by
      filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hrho)] with z hz
      linarith [div_pos hz hrho]
    have heps_lt1 : ∀ᶠ z in l, 1 - U z / R < 1 := by
      have ht : Tendsto (fun z => 1 - U z / R) (nhds rho) (nhds 0) := by
        have h0 : (fun z => 1 - U z / R) rho = 0 := by simp [hUR, div_self hRne]
        rw [show (0:ℝ) = (fun z => 1 - U z / R) rho from h0.symm]
        exact (continuousAt_const.sub (hUc.div_const R)).tendsto
      exact (ht.eventually (Iio_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds
    have hrt : Tendsto (fun z => (1 - U z / R) / (1 - z / rho)) l (nhds lam) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [linearization_bound U R rho lam hR hrho hlam hUR hUd (ε/2) (by positivity), h_dpos] with z hz hdz
      rw [Real.dist_eq]
      have hdn : (1 - z / rho) ≠ 0 := ne_of_gt hdz
      have hrz : rho - z ≠ 0 := by intro h; apply hdn; field_simp; linarith
      have h1 : (1 - U z / R) / (1 - z / rho) - lam = (1 - U z / R - lam * (1 - z / rho)) / (1 - z / rho) := by field_simp
      rw [h1, abs_div, abs_of_pos hdz]
      calc _ ≤ ε / 2 * (1 - z / rho) / (1 - z / rho) := div_le_div_of_nonneg_right hz (le_of_lt hdz)
        _ = ε / 2 := mul_div_cancel_right₀ _ hdn
        _ < ε := by linarith
    have hrp : Tendsto (fun z => ((1 - U z / R) / (1 - z / rho)) ^ (alpha + 1)) l (nhds (lam ^ (alpha + 1))) :=
      Tendsto.rpow hrt (tendsto_const_nhds (x := alpha + 1)) (Or.inl (ne_of_gt hlam))
    have hnt : Tendsto (fun z => -Real.log (1 - z / rho)) l atTop := by
      have hd0 : Tendsto (fun z => 1 - z / rho) (nhds rho) (nhds 0) := by
        have h0 : (fun z => 1 - z / rho) rho = 0 := by simp [div_self hrhone]
        rw [show (0:ℝ) = (fun z => 1 - z / rho) rho from h0.symm]
        exact (by fun_prop : ContinuousAt (fun z => 1 - z / rho) rho).tendsto
      exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hd0.mono_left nhdsWithin_le_nhds) (h_dpos.mono fun z hz => mem_Ioi.mpr hz)))
    have hlr : Tendsto (fun z => (-Real.log (1 - U z / R)) / (-Real.log (1 - z / rho))) l (nhds 1) := by
      have h3 : Tendsto (fun z => -Real.log ((1 - U z / R) / (1 - z / rho)) / -Real.log (1 - z / rho) + 1) l (nhds (0 + 1)) :=
        (((Real.continuousAt_log (ne_of_gt hlam)).tendsto.comp hrt).neg.div_atTop hnt).add tendsto_const_nhds
      simp only [zero_add] at h3; apply Tendsto.congr' _ h3
      filter_upwards [heps_pos, h_dpos, hdel_lt1] with z he hd hd1
      show -Real.log ((1 - U z / R) / (1 - z / rho)) / -Real.log (1 - z / rho) + 1 = -Real.log (1 - U z / R) / -Real.log (1 - z / rho)
      rw [Real.log_div (ne_of_gt he) (ne_of_gt hd), neg_sub, sub_div,
          show Real.log (1 - z / rho) / -Real.log (1 - z / rho) = -1 from by rw [div_neg, div_self (ne_of_lt (Real.log_neg hd hd1))]]
      ring
    have hpr : Tendsto (fun z => ((1 - U z / R) / (1 - z / rho)) ^ (alpha + 1) * ((-Real.log (1 - U z / R)) / (-Real.log (1 - z / rho))) ^ (k + 1)) l (nhds (lam ^ (alpha + 1))) := by
      simpa [one_pow, mul_one] using hrp.mul (hlr.pow (k + 1))
    filter_upwards [hpr.eventually_le_const (by linarith : lam ^ (alpha + 1) < lam ^ (alpha + 1) + 1), heps_pos, h_dpos, heps_lt1, hdel_lt1] with z hb he hd he1 hd1
    rw [abs_of_neg (Real.log_neg he he1), abs_of_neg (Real.log_neg hd hd1)]
    rw [Real.div_rpow (le_of_lt he) (le_of_lt hd), div_pow, div_mul_div_comm] at hb
    rwa [div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hd _) (pow_pos (by linarith [Real.log_neg hd hd1]) _))] at hb
  have h_diff_bound : ∀ᶠ z in nhdsWithin rho (Iio rho),
      |c| * |(1 - U z / R) ^ alpha * (Real.log (1 - U z / R)) ^ k -
           (lam * (1 - z / rho)) ^ alpha * (Real.log (lam * (1 - z / rho))) ^ k| ≤
      (|c| * (lam ^ alpha + 1) / R) *
        ((1 - z / rho) ^ (alpha + 1) * |Real.log (1 - z / rho)| ^ (k + 1)) := by
    set l := nhdsWithin rho (Iio rho)
    have hrhone : rho ≠ 0 := ne_of_gt hrho
    have heps_pos : ∀ᶠ z in l, 0 < 1 - U z / R :=
      hU_lt.mono fun z hz => sub_pos.mpr ((div_lt_one hR).mpr hz)
    have hdel_lt1 : ∀ᶠ z in l, 1 - z / rho < 1 := by
      filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hrho)] with z hz
      linarith [div_pos hz hrho]
    have heps_lt1 : ∀ᶠ z in l, 1 - U z / R < 1 := by
      have ht : Tendsto (fun z => 1 - U z / R) (nhds rho) (nhds 0) := by
        have h0 : (fun z => 1 - U z / R) rho = 0 := by simp [hUR, div_self hRne]
        rw [show (0:ℝ) = (fun z => 1 - U z / R) rho from h0.symm]
        exact (continuousAt_const.sub (hUc.div_const R)).tendsto
      exact (ht.eventually (Iio_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds
    have hrt : Tendsto (fun z => (1 - U z / R) / (1 - z / rho)) l (nhds lam) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [linearization_bound U R rho lam hR hrho hlam hUR hUd (ε/2) (by positivity), h_dpos] with z hz hdz
      rw [Real.dist_eq]
      have hdn : (1 - z / rho) ≠ 0 := ne_of_gt hdz
      have hrz : rho - z ≠ 0 := by intro h; apply hdn; field_simp; linarith
      have h1 : (1 - U z / R) / (1 - z / rho) - lam = (1 - U z / R - lam * (1 - z / rho)) / (1 - z / rho) := by field_simp
      rw [h1, abs_div, abs_of_pos hdz]
      calc _ ≤ ε / 2 * (1 - z / rho) / (1 - z / rho) := div_le_div_of_nonneg_right hz (le_of_lt hdz)
        _ = ε / 2 := mul_div_cancel_right₀ _ hdn
        _ < ε := by linarith
    have hnt : Tendsto (fun z => -Real.log (1 - z / rho)) l atTop := by
      have hd0 : Tendsto (fun z => 1 - z / rho) (nhds rho) (nhds 0) := by
        have h0 : (fun z => 1 - z / rho) rho = 0 := by simp [div_self hrhone]
        rw [show (0:ℝ) = (fun z => 1 - z / rho) rho from h0.symm]
        exact (by fun_prop : ContinuousAt (fun z => 1 - z / rho) rho).tendsto
      exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hd0.mono_left nhdsWithin_le_nhds) (h_dpos.mono fun z hz => mem_Ioi.mpr hz)))
    have hlr : Tendsto (fun z => (-Real.log (1 - U z / R)) / (-Real.log (1 - z / rho))) l (nhds 1) := by
      have h3 : Tendsto (fun z => -Real.log ((1 - U z / R) / (1 - z / rho)) / -Real.log (1 - z / rho) + 1) l (nhds (0 + 1)) :=
        (((Real.continuousAt_log (ne_of_gt hlam)).tendsto.comp hrt).neg.div_atTop hnt).add tendsto_const_nhds
      simp only [zero_add] at h3; apply Tendsto.congr' _ h3
      filter_upwards [heps_pos, h_dpos, hdel_lt1] with z he hd hd1
      show -Real.log ((1 - U z / R) / (1 - z / rho)) / -Real.log (1 - z / rho) + 1 = -Real.log (1 - U z / R) / -Real.log (1 - z / rho)
      rw [Real.log_div (ne_of_gt he) (ne_of_gt hd), neg_sub, sub_div,
          show Real.log (1 - z / rho) / -Real.log (1 - z / rho) = -1 from by rw [div_neg, div_self (ne_of_lt (Real.log_neg hd hd1))]]
      ring
    have hgr : Tendsto (fun z =>
        ((1 - U z / R) / (1 - z / rho)) ^ alpha *
        ((-Real.log (1 - U z / R)) / (-Real.log (1 - z / rho))) ^ k) l (nhds (lam ^ alpha)) := by
      simpa [one_pow, mul_one] using
        (Tendsto.rpow hrt (tendsto_const_nhds (x := alpha)) (Or.inl (ne_of_gt hlam))).mul
          (hlr.pow k)
    have hld : Tendsto (fun z => (-Real.log (lam * (1 - z / rho))) / (-Real.log (1 - z / rho))) l (nhds 1) := by
      have h1 : Tendsto (fun z => (-Real.log lam) / (-Real.log (1 - z / rho)) + 1) l (nhds (0 + 1)) :=
        (tendsto_const_nhds.div_atTop hnt).add tendsto_const_nhds
      simp only [zero_add] at h1; apply Tendsto.congr' _ h1
      filter_upwards [h_dpos, hdel_lt1] with z hd hd1
      rw [show -Real.log (lam * (1 - z / rho)) = -Real.log lam + (-Real.log (1 - z / rho)) from by
        rw [Real.log_mul (ne_of_gt hlam) (ne_of_gt hd)]; ring]
      rw [add_div, show -Real.log (1 - z / rho) / -Real.log (1 - z / rho) = 1 from
        div_self (ne_of_gt (by linarith [Real.log_neg hd hd1]))]
    have hgd : Tendsto (fun z =>
        lam ^ alpha * ((-Real.log (lam * (1 - z / rho))) / (-Real.log (1 - z / rho))) ^ k) l (nhds (lam ^ alpha)) := by
      simpa [one_pow, mul_one] using tendsto_const_nhds.mul (hld.pow k)
    have hQ : Tendsto (fun z =>
        ((1 - U z / R) / (1 - z / rho)) ^ alpha *
        ((-Real.log (1 - U z / R)) / (-Real.log (1 - z / rho))) ^ k -
        lam ^ alpha * ((-Real.log (lam * (1 - z / rho))) / (-Real.log (1 - z / rho))) ^ k) l (nhds 0) := by
      have : (0:ℝ) = lam ^ alpha - lam ^ alpha := by ring
      rw [this]; exact hgr.sub hgd
    set Cslp := |alpha * lam ^ (alpha - 1)| + 1
    have hslope : ∀ᶠ x in nhds lam, |x ^ alpha - lam ^ alpha| ≤ Cslp * |x - lam| := by
      have hda : HasDerivAt (· ^ alpha) (alpha * lam ^ (alpha - 1)) lam :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hlam))
      rw [hasDerivAt_iff_isLittleO] at hda
      filter_upwards [hda.bound one_pos] with x hx
      simp only [Real.norm_eq_abs, smul_eq_mul] at hx
      have h1 : x ^ alpha - lam ^ alpha =
        (x ^ alpha - lam ^ alpha - (x - lam) * (alpha * lam ^ (alpha - 1))) +
        (x - lam) * (alpha * lam ^ (alpha - 1)) := by ring
      rw [h1]
      calc |_ + _| ≤ |x ^ alpha - lam ^ alpha - (x - lam) * (alpha * lam ^ (alpha - 1))| +
            |(x - lam) * (alpha * lam ^ (alpha - 1))| := abs_add_le _ _
        _ ≤ 1 * |x - lam| + |alpha * lam ^ (alpha - 1)| * |x - lam| := by
            linarith [hx, show |(x - lam) * (alpha * lam ^ (alpha - 1))| =
              |alpha * lam ^ (alpha - 1)| * |x - lam| from by rw [abs_mul, mul_comm]]
        _ = Cslp * |x - lam| := by ring
    have hslope_comp : ∀ᶠ z in l,
        |(((1 - U z / R) / (1 - z / rho)) ^ alpha - lam ^ alpha)| ≤
        Cslp * |(1 - U z / R) / (1 - z / rho) - lam| :=
      hrt.eventually hslope
    have hquad_ratio : ∀ᶠ z in l, |(1 - U z / R) / (1 - z / rho) - lam| ≤ (1 - z / rho) / R := by
      filter_upwards [hUquad, h_dpos] with z hq hd
      have hdn' : (1 - z / rho) ≠ 0 := ne_of_gt hd
      have hrz' : rho - z ≠ 0 := by intro h; apply hdn'; field_simp; linarith
      have h1 : (1 - U z / R) / (1 - z / rho) - lam = (1 - U z / R - lam * (1 - z / rho)) / (1 - z / rho) := by field_simp
      rw [h1, abs_div, abs_of_pos hd, div_le_div_iff₀ hd hR]
      have h3 := mul_le_mul_of_nonneg_right hq (le_of_lt hR)
      have h4 : (1 - z / rho) ^ 2 * (1 / R) * R = (1 - z / rho) ^ 2 := by field_simp
      rw [h4] at h3; nlinarith [sq_nonneg (1 - z / rho)]
    have hlr_diff_bound : ∀ᶠ z in l,
        |(-Real.log (1 - U z / R)) / (-Real.log (1 - z / rho)) -
         (-Real.log (lam * (1 - z / rho))) / (-Real.log (1 - z / rho))| ≤
        2 * (1 - z / rho) / (R * lam * (-Real.log (1 - z / rho))) := by
      filter_upwards [heps_pos, h_dpos, hdel_lt1, hUquad, h_lin] with z he hd hd1 hq hlin
      have hld_pos : 0 < lam * (1 - z / rho) := mul_pos hlam hd
      have hnlg : 0 < -Real.log (1 - z / rho) := by linarith [Real.log_neg hd hd1]
      have heps_ge : lam / 2 * (1 - z / rho) ≤ 1 - U z / R := by
        have := (abs_le.mp hlin).1; linarith
      set d' := 1 - z / rho
      set eps := 1 - U z / R
      have hRn : R ≠ 0 := ne_of_gt hR
      have hlamn : lam ≠ 0 := ne_of_gt hlam
      rw [show (-Real.log eps) / (-Real.log d') - (-Real.log (lam * d')) / (-Real.log d') =
        (Real.log (lam * d') - Real.log eps) / (-Real.log d') from by ring,
        abs_div, abs_of_pos hnlg,
        show 2 * d' / (R * lam * (-Real.log d')) = (2 * d' / (R * lam)) / (-Real.log d') from by ring]
      apply div_le_div_of_nonneg_right _ (le_of_lt hnlg)
      rcases le_total eps (lam * d') with hle | hle
      · rw [abs_of_nonneg (by linarith [Real.log_le_log he hle])]
        calc Real.log (lam * d') - Real.log eps
            ≤ (lam * d' - eps) / eps := by
              rw [← Real.log_div (ne_of_gt hld_pos) (ne_of_gt he)]
              have := Real.log_le_sub_one_of_pos (div_pos hld_pos he)
              have : lam * d' / eps - 1 = (lam * d' - eps) / eps := by field_simp
              linarith
          _ ≤ (lam * d' - eps) / (lam / 2 * d') :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith [heps_ge])
          _ ≤ 2 * d' / (R * lam) := by
              calc _ ≤ (d' ^ 2 * (1 / R)) / (lam / 2 * d') := by
                    apply div_le_div_of_nonneg_right _ (by positivity)
                    have := abs_le.mp (show |eps - lam * d'| ≤ d' ^ 2 * (1 / R) from hq); linarith
                  _ = 2 * d' / (R * lam) := by field_simp
      · rw [abs_of_nonpos (by linarith [Real.log_le_log hld_pos hle])]
        calc -(Real.log (lam * d') - Real.log eps) = Real.log eps - Real.log (lam * d') := by ring
          _ ≤ (eps - lam * d') / (lam * d') := by
              rw [← Real.log_div (ne_of_gt he) (ne_of_gt hld_pos)]
              have := Real.log_le_sub_one_of_pos (div_pos he hld_pos)
              have : eps / (lam * d') - 1 = (eps - lam * d') / (lam * d') := by field_simp
              linarith
          _ ≤ (eps - lam * d') / (lam / 2 * d') :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
          _ ≤ 2 * d' / (R * lam) := by
              calc _ ≤ (d' ^ 2 * (1 / R)) / (lam / 2 * d') := by
                    apply div_le_div_of_nonneg_right _ (by positivity)
                    have := abs_le.mp (show |eps - lam * d'| ≤ d' ^ 2 * (1 / R) from hq); linarith
                  _ = 2 * d' / (R * lam) := by field_simp
    have hmax_lr : ∀ᶠ z in l,
        max (|(-Real.log (1 - U z / R)) / (-Real.log (1 - z / rho))|)
            (|(-Real.log (lam * (1 - z / rho))) / (-Real.log (1 - z / rho))|) ≤ 2 := by
      filter_upwards [hlr.eventually (Ioo_mem_nhds (by linarith : (0:ℝ) < 1) (by linarith : (1:ℝ) < 2)),
                       hld.eventually (Ioo_mem_nhds (by linarith : (0:ℝ) < 1) (by linarith : (1:ℝ) < 2))] with z h1 h2
      simp only [max_le_iff, abs_le]
      constructor <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hgr_bound : ∀ᶠ z in l,
        |((-Real.log (1 - U z / R)) / (-Real.log (1 - z / rho))) ^ k| ≤ 2 ^ k := by
      filter_upwards [hlr.eventually (Ioo_mem_nhds (by linarith : (0:ℝ) < 1) (by linarith : (1:ℝ) < 2))] with z h1
      rw [abs_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [abs_le]; constructor <;> linarith [h1.1, h1.2]) k
    set A := Cslp / R * 2 ^ k
    set B := lam ^ alpha * 2 * ↑k * 2 ^ (k - 1) / (R * lam)
    have hAB : Tendsto (fun z => (A + B / (-Real.log (1 - z / rho))) / (-Real.log (1 - z / rho))) l (nhds 0) := by
      have h1 : Tendsto (fun z => A / (-Real.log (1 - z / rho))) l (nhds 0) := tendsto_const_nhds.div_atTop hnt
      have h2 : Tendsto (fun z => B / (-Real.log (1 - z / rho)) / (-Real.log (1 - z / rho))) l (nhds 0) :=
        (tendsto_const_nhds.div_atTop hnt).div_atTop hnt
      have h3 := h1.add h2
      simp only [zero_add] at h3
      apply Tendsto.congr' _ h3
      filter_upwards with z; ring
    have hAB_bound := hAB.eventually_le_const (show (0:ℝ) < (lam ^ alpha + 1) / R by positivity)
    have hlamd_lt1 : ∀ᶠ z in l, lam * (1 - z / rho) < 1 := by
      have : Tendsto (fun z => lam * (1 - z / rho)) (nhds rho) (nhds 0) := by
        have h0 : lam * (1 - rho / rho) = 0 := by simp [div_self hrhone]
        rw [show (0:ℝ) = lam * (1 - rho / rho) from h0.symm]
        exact (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.div_const _))).tendsto
      exact (this.eventually (Iio_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hslope_comp, hquad_ratio, hlr_diff_bound, hmax_lr, hgr_bound,
                     hAB_bound, heps_pos, h_dpos, heps_lt1, hdel_lt1, hUquad, hlamd_lt1]
      with z hslp hqr hlrdb hmx hgrb hab he hd he1 hd1 hquad hld1
    by_cases hc : c = 0
    · simp [hc]
    set d' := 1 - z / rho
    set eps := 1 - U z / R
    have hdn : d' ≠ 0 := ne_of_gt hd
    have hld_pos : 0 < lam * d' := mul_pos hlam hd
    have hnlg : 0 < -Real.log d' := by linarith [Real.log_neg hd hd1]
    have h_abs_log : |Real.log d'| = -Real.log d' := abs_of_neg (Real.log_neg hd hd1)
    have hlog_eps_neg : Real.log eps < 0 := Real.log_neg he he1
    have hlog_ld_neg : Real.log (lam * d') < 0 := Real.log_neg hld_pos hld1
    have h_diff_abs : |eps ^ alpha * (Real.log eps) ^ k - (lam * d') ^ alpha * (Real.log (lam * d')) ^ k| =
        |eps ^ alpha * (-Real.log eps) ^ k - (lam * d') ^ alpha * (-Real.log (lam * d')) ^ k| := by
      have h1 : ∀ (x : ℝ), (Real.log x) ^ k = (-1:ℝ) ^ k * (-Real.log x) ^ k := by
        intro x; rw [show -Real.log x = (-1:ℝ) * Real.log x from by ring, mul_pow,
          show (-1:ℝ) ^ k * ((-1:ℝ) ^ k * Real.log x ^ k) = ((-1:ℝ) ^ k) ^ 2 * Real.log x ^ k from by ring,
          ← pow_mul, show k * 2 = 2 * k from by ring, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [h1 eps, h1 (lam * d')]
      rw [show eps ^ alpha * ((-1:ℝ) ^ k * (-Real.log eps) ^ k) -
            (lam * d') ^ alpha * ((-1:ℝ) ^ k * (-Real.log (lam * d')) ^ k) =
            (-1:ℝ) ^ k * (eps ^ alpha * (-Real.log eps) ^ k -
            (lam * d') ^ alpha * (-Real.log (lam * d')) ^ k) from by ring]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h_diff_split : eps ^ alpha * (-Real.log eps) ^ k - (lam * d') ^ alpha * (-Real.log (lam * d')) ^ k =
        d' ^ alpha * (-Real.log d') ^ k *
        (((eps / d') ^ alpha * ((-Real.log eps) / (-Real.log d')) ^ k) -
         lam ^ alpha * ((-Real.log (lam * d')) / (-Real.log d')) ^ k) := by
      have h1 : eps ^ alpha = d' ^ alpha * (eps / d') ^ alpha := by
        rw [Real.div_rpow (le_of_lt he) (le_of_lt hd), mul_div_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hd _))]
      have h2 : (lam * d') ^ alpha = d' ^ alpha * lam ^ alpha := by
        rw [Real.mul_rpow (le_of_lt hlam) (le_of_lt hd)]; ring
      have h3 : (-Real.log eps) ^ k = (-Real.log d') ^ k * ((-Real.log eps) / (-Real.log d')) ^ k := by
        rw [div_pow, mul_div_cancel₀ _ (ne_of_gt (pow_pos hnlg k))]
      have h4 : (-Real.log (lam * d')) ^ k = (-Real.log d') ^ k * ((-Real.log (lam * d')) / (-Real.log d')) ^ k := by
        rw [div_pow, mul_div_cancel₀ _ (ne_of_gt (pow_pos hnlg k))]
      rw [h1, h2, h3, h4]; ring
    set P := (eps / d') ^ alpha * ((-Real.log eps) / (-Real.log d')) ^ k
    set Q := lam ^ alpha * ((-Real.log (lam * d')) / (-Real.log d')) ^ k
    have h_PQ_bound : |P - Q| ≤ d' *
        (A + B / (-Real.log d')) := by
      have heq : P - Q = ((eps / d') ^ alpha - lam ^ alpha) * ((-Real.log eps) / (-Real.log d')) ^ k +
              lam ^ alpha * (((-Real.log eps) / (-Real.log d')) ^ k - ((-Real.log (lam * d')) / (-Real.log d')) ^ k) := by
        simp only [P, Q]; ring_nf
      rw [heq]
      have h_t1 : |((eps / d') ^ alpha - lam ^ alpha) * ((-Real.log eps) / (-Real.log d')) ^ k| ≤ d' * A := by
        rw [abs_mul]
        calc |(eps / d') ^ alpha - lam ^ alpha| * |((-Real.log eps) / (-Real.log d')) ^ k|
            ≤ (Cslp * |eps / d' - lam|) * (2 ^ k) := by
              apply mul_le_mul (hslp) (hgrb) (abs_nonneg _) (by positivity)
          _ ≤ (Cslp * (d' / R)) * (2 ^ k) := by gcongr
          _ = d' * A := by simp only [A]; ring
      have h_t2 : |lam ^ alpha * (((-Real.log eps) / (-Real.log d')) ^ k - ((-Real.log (lam * d')) / (-Real.log d')) ^ k)| ≤ d' * (B / (-Real.log d')) := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hlam) _)]
        calc lam ^ alpha * |_|
            ≤ lam ^ alpha * (|(-Real.log eps / -Real.log d') - (-Real.log (lam * d') / -Real.log d')| *
              ↑k * max (|(-Real.log eps / -Real.log d')|) (|(-Real.log (lam * d') / -Real.log d')|) ^ (k - 1)) := by
              gcongr; exact abs_pow_sub_pow_le _ _ k
          _ ≤ lam ^ alpha * (2 * d' / (R * lam * (-Real.log d')) * ↑k * 2 ^ (k - 1)) := by
              gcongr
          _ = d' * (B / (-Real.log d')) := by simp only [B]; ring
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ ≤ d' * A + d' * (B / (-Real.log d')) := by linarith [h_t1, h_t2]
        _ = d' * (A + B / (-Real.log d')) := by ring
    rw [h_diff_abs, h_diff_split, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (le_of_lt hd) _),
        abs_of_nonneg (pow_nonneg (le_of_lt hnlg) _)]
    calc |c| * (d' ^ alpha * (-Real.log d') ^ k * |P - Q|)
        ≤ |c| * (d' ^ alpha * (-Real.log d') ^ k * (d' * (A + B / (-Real.log d')))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
          apply mul_le_mul_of_nonneg_left h_PQ_bound
          exact mul_nonneg (Real.rpow_nonneg hd.le _) (pow_nonneg hnlg.le _)
      _ ≤ |c| * (lam ^ alpha + 1) / R * (d' ^ (alpha + 1) * |Real.log d'| ^ (k + 1)) := by
          rw [h_abs_log]
          have hda1 : d' ^ alpha * d' = d' ^ (alpha + 1) := by
            nth_rw 2 [show d' = d' ^ (1:ℝ) from (Real.rpow_one d').symm]; rw [← Real.rpow_add hd]
          have hpk1 : (-Real.log d') ^ k * (-Real.log d') = (-Real.log d') ^ (k + 1) := by ring
          have h1 := mul_nonneg (abs_nonneg c) (mul_nonneg (Real.rpow_nonneg hd.le alpha) (pow_nonneg hnlg.le k))
          have h2 := mul_nonneg (Real.rpow_nonneg hd.le (alpha + 1)) (pow_nonneg hnlg.le (k + 1))
          calc |c| * (d' ^ alpha * (-Real.log d') ^ k * (d' * (A + B / (-Real.log d'))))
              = |c| * (d' ^ (alpha + 1) * ((-Real.log d') ^ (k + 1) * ((A + B / (-Real.log d')) / (-Real.log d')))) := by
                congr 1; rw [← hda1, ← hpk1]
                have hlne : Real.log d' ≠ 0 := ne_of_lt (Real.log_neg hd hd1)
                field_simp [hlne]
            _ ≤ |c| * (d' ^ (alpha + 1) * ((-Real.log d') ^ (k + 1) * ((lam ^ alpha + 1) / R))) := by
                apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
                apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hd.le _)
                exact mul_le_mul_of_nonneg_left hab (pow_nonneg hnlg.le _)
            _ = |c| * (lam ^ alpha + 1) / R * (d' ^ (alpha + 1) * (-Real.log d') ^ (k + 1)) := by ring
  filter_upwards [h_pull, h_ratio_bound, h_diff_bound, h_dpos, hU_lt]
    with z hpb hratio hdiff hdz hUz
  set d := 1 - z / rho
  set eps := 1 - U z / R
  have heps_pos : 0 < eps := sub_pos.mpr ((div_lt_one hR).mpr hUz)
  calc |B (U z) - B R - c * (lam * d) ^ alpha * (Real.log (lam * d)) ^ k|
      ≤ |B (U z) - B R - c * eps ^ alpha * (Real.log eps) ^ k| +
        |c| * |eps ^ alpha * (Real.log eps) ^ k -
              (lam * d) ^ alpha * (Real.log (lam * d)) ^ k| := by
          have h1 := abs_sub_le (B (U z) - B R) (c * eps ^ alpha * (Real.log eps) ^ k)
            (c * (lam * d) ^ alpha * (Real.log (lam * d)) ^ k)
          have h2 : |c * eps ^ alpha * (Real.log eps) ^ k -
                      c * (lam * d) ^ alpha * (Real.log (lam * d)) ^ k| =
                     |c| * |eps ^ alpha * (Real.log eps) ^ k -
                            (lam * d) ^ alpha * (Real.log (lam * d)) ^ k| := by
            rw [← abs_mul]; congr 1; ring
          linarith
    _ ≤ eps ^ (alpha + 1) * |Real.log eps| ^ (k + 1) +
        |c| * |eps ^ alpha * (Real.log eps) ^ k -
              (lam * d) ^ alpha * (Real.log (lam * d)) ^ k| := by linarith [hpb]
    _ ≤ (lam ^ (alpha + 1) + 1) * (d ^ (alpha + 1) * |Real.log d| ^ (k + 1)) +
        (|c| * (lam ^ alpha + 1) / R) * (d ^ (alpha + 1) * |Real.log d| ^ (k + 1)) := by
          linarith [hratio, hdiff]
    _ = d ^ (alpha + 1) * |Real.log d| ^ (k + 1) *
        (|c| * (lam ^ alpha + 1) / R + lam ^ (alpha + 1) + 1) := by ring

end TransportTheorem

end TroupeTransport
