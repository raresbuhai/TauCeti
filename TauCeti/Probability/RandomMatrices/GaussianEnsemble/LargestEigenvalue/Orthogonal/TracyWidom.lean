/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Determinantal.TracyWidom
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.SpecialFunctions.Airy.HastingsMcLeod.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Edge
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Order.Filter.AtTopBot.Parity
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Corner
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Orthogonal.EvenSize
import TauCeti.Topology.Order.Monotone.JointContinuity

/-!
# The Tracy–Widom limit of the largest GOE eigenvalue

The GOE Tracy–Widom distribution function is `F₁(s) = √F₂(s) exp(-½ ∫ₛ^∞ q(x) dx)`
(`TauCeti.tracyWidomOne`), where `F₂ = TauCeti.tracyWidomTwo` and `q` is the Hastings–McLeod
solution of the Painlevé II equation `q'' = x q + 2 q³`. This file proves the limit theorem of Tracy
and Widom for the largest eigenvalue of the GOE of size `N`,

`P(N^{2/3} (λ_max - 2) ≤ s) → F₁(s)`,

along all sizes `N`, and convergence in distribution to the law with distribution function `F₁`.

The limit along the even sizes is proved in
`TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Orthogonal.EvenSize`.
For an odd size `N ≥ 3`, the distribution function of `√N λ_max` lies between those of the sizes
`N + 1` and `N - 1`, since a GOE matrix is, up to the normalization, a principal submatrix of one of
larger size (`TauCeti.Probability.measureReal_sqrt_mul_iSup_eigenvalues_gaussianEnsemble_le_of_le`).
In the edge scaling this compares `s` with thresholds that tend to `s`
(`TauCeti.tendsto_edgeShift_add_one`, `TauCeti.tendsto_edgeShift_add_one_left`), and the convergence
of the monotone distribution functions to the continuous `F₁` also holds with converging thresholds.

As a limit of distribution functions, `F₁` is nondecreasing, so its logarithmic derivative
`½ (r + q)`, for `r(s) = ∫ₛ^∞ q²`, is nonnegative. With `r' = -q²` this gives the lower tail bound
`F₁(s) ≤ F₁(a) exp(¼ + r(a) (s - a) / 4)` for `s ≤ a`, and so `F₁(s) → 0` as `s → -∞`. Moreover
`F₁` is strictly increasing: on an interval where it is constant, `q = -r`, and differentiating
twice gives `q'' = 2 q³`, so the Painlevé II equation forces `x q(x) = 0`, against `r > 0`.

## Main definitions

* `TauCeti.tracyWidomOneMeasure`: the GOE Tracy–Widom law, the probability measure on `ℝ` with
  distribution function `F₁`.

## Main results

* `tendsto_measureReal_goeMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomOne`: the
  Tracy–Widom limit for the GOE measure (this and the next three are in `TauCeti.Probability`).
* `tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_tracyWidomOne`: the limit for
  random matrices with the GOE law, in particular for those built from Gaussian coordinates.
* `tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_of_painleveII`: the same limit,
  for any solution `q` of the Painlevé II equation on `(s, ∞)` with `q(x) ~ Ai(x)` as `x → ∞`.
* `tendstoInDistribution_mul_iSup_eigenvalues_gaussianEnsemble_sub_tracyWidomOneMeasure`:
  convergence in distribution to the GOE Tracy–Widom law.
* `TauCeti.strictMono_tracyWidomOne`, `TauCeti.tendsto_tracyWidomOne_atBot`: `F₁` is strictly
  increasing and tends to `0` at `-∞`.
* `TauCeti.cdf_tracyWidomOneMeasure`: `F₁` is the distribution function of the GOE Tracy–Widom law.
* `TauCeti.tracyWidomOne_le_mul_exp`: `F₁(s)` decays at least exponentially as `s → -∞`.

## References

* C. A. Tracy and H. Widom, *On orthogonal and symplectic matrix ensembles*, Comm. Math. Phys. 177
  (1996), 727–754.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Theorem 3.1.7, (3.1.13) and §3.9.
-/

public section

noncomputable section

open Asymptotics MeasureTheory ProbabilityTheory Filter Set selfAdjoint
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ}

namespace TauCeti.Probability

/-! ### The limit theorem -/

/-- The distribution function at `s` of `N^{2/3} (λ_max - 2)` for the GOE of size `N`. -/
private def edgeDistribution (N : ℕ) (s : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1).real {g | (N : ℝ) ^ (2 / 3 : ℝ) *
    ((⨆ i, (isHermitian_gaussianEnsemble 1 N g).eigenvalues i) - 2) ≤ s}

private theorem monotone_edgeDistribution (N : ℕ) : Monotone (edgeDistribution N) :=
  fun _ _ h ↦ measureReal_mono fun _ hg ↦ le_trans hg h

/-- `N^{2/3} (λ - 2) ≤ s` is the event `√N λ ≤ 2 √N + N^{-1/6} s`. -/
private theorem edge_le_iff {N : ℕ} (hN : N ≠ 0) (l s : ℝ) : (N : ℝ) ^ (2 / 3 : ℝ) * (l - 2) ≤ s ↔
    √(N : ℝ) * l ≤ 2 * √(N : ℝ) + ((N : ℝ) ^ (1 / 6 : ℝ))⁻¹ * s := by
  have hN' : (0 : ℝ) < N := by positivity
  have h6 : 0 < (N : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have h : (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) ^ (1 / 6 : ℝ) * √(N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN']
    norm_num
  rw [h, ← sub_le_iff_le_add', inv_mul_eq_div, le_div_iff₀ h6]
  exact iff_of_eq (by ring_nf)

/-- Comparison of the sizes `M ≤ N`: the distribution function of size `N` at `s` is at most that
of size `M` at the matching threshold. -/
private theorem edgeDistribution_le {M N : ℕ} (hM : M ≠ 0) (hMN : M ≤ N) (s : ℝ) :
    edgeDistribution N s ≤ edgeDistribution M (edgeShift M N s) ∧
      edgeDistribution N (edgeShift N M s) ≤ edgeDistribution M s := by
  have : NeZero M := ⟨hM⟩
  have hN : N ≠ 0 := by omega
  have key := measureReal_sqrt_mul_iSup_eigenvalues_gaussianEnsemble_le_of_le 1 hMN
    (HasLaw.id (μ := Measure.pi fun _ : Fin M × Fin M ↦ gaussianReal 0 1))
    (HasLaw.id (μ := Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1))
  simp only [edgeDistribution, edge_le_iff hM, edge_le_iff hN, two_mul_sqrt_add_inv_mul_edgeShift
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero hM) : (0 : ℝ) < M), two_mul_sqrt_add_inv_mul_edgeShift
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN) : (0 : ℝ) < N)]
  exact ⟨key _, key _⟩

/-- The limit along the even sizes. -/
private theorem tendsto_edgeDistribution_even (s : ℝ) :
    Tendsto (fun k : ℕ ↦ edgeDistribution (2 * (k + 1)) s) atTop (𝓝 (tracyWidomOne s)) :=
  tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_even_sub_le_tracyWidomOne
    (fun _ ↦ HasLaw.id) s

/-- Along the even sizes the convergence holds with converging thresholds. -/
private theorem tendsto_edgeDistribution_even_of_tendsto {s : ℝ} {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun k : ℕ ↦ edgeDistribution (2 * (k + 1)) (u k)) atTop (𝓝 (tracyWidomOne s)) :=
  (Eventually.tendsto_prod_nhds_of_monotone (F := fun k : ℕ ↦ edgeDistribution (2 * (k + 1)))
    (.of_forall fun _ ↦ monotone_edgeDistribution _) tendsto_edgeDistribution_even
    continuous_tracyWidomOne.continuousAt).comp (tendsto_id.prodMk hu)

/-- For odd sizes `N ≥ 3` the distribution function lies between those of the two neighbouring even
sizes, at thresholds that converge to `s` as `N → ∞`. -/
private theorem tendsto_edgeDistribution_odd (s : ℝ) :
    Tendsto (fun k : ℕ ↦ edgeDistribution (2 * k + 1) s) atTop (𝓝 (tracyWidomOne s)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hx (a : ℕ) : Tendsto (fun k : ℕ ↦ (((2 * k + a : ℕ) : ℝ), s)) atTop (atTop ×ˢ 𝓝 s) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun k ↦ by simp only [id]; omega) tendsto_id)).prodMk tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ((tendsto_edgeDistribution_even_of_tendsto
    ((tendsto_edgeShift_add_one_left s).comp (hx 1))).comp (tendsto_add_atTop_nat 1))
    (tendsto_edgeDistribution_even_of_tendsto ((tendsto_edgeShift_add_one s).comp (hx 2)))
    (fun k ↦ ?_) fun k ↦ ?_
  · have h := (edgeDistribution_le (2 * (k + 1)).succ_ne_zero (Nat.le_succ _) s).2
    rwa [Nat.cast_succ (2 * (k + 1)).succ] at h
  · have h := (edgeDistribution_le (M := 2 * (k + 1)) (by omega) (Nat.le_succ _) s).1
    rwa [Nat.cast_succ (2 * (k + 1))] at h

/-- The limit along all sizes. -/
private theorem tendsto_edgeDistribution (s : ℝ) :
    Tendsto (fun n : ℕ ↦ edgeDistribution (n + 1) s) atTop (𝓝 (tracyWidomOne s)) :=
  tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one (tendsto_edgeDistribution_odd s)
    (tendsto_edgeDistribution_even s)

/-- If the matrix `goeMatrix N G`, `N ≠ 0`, has the GOE law, then the distribution function of
`N^{2/3} (λ_max - 2)` is a probability under the GOE measure. -/
private theorem measureReal_edge_iSup_eigenvalues_le {N : ℕ} [NeZero N] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Fin N × Fin N → ℝ}
    (hG : HasLaw (fun ω ↦ goeMatrix N (G ω)) (goeMeasure N) P) (s : ℝ) :
    P.real {ω | (N : ℝ) ^ (2 / 3 : ℝ) *
        ((⨆ i, (isHermitian_gaussianEnsemble 1 N (G ω)).eigenvalues i) - 2) ≤ s} =
      (goeMeasure N).real {H | ∀ i, (N : ℝ) ^ (2 / 3 : ℝ) * (orderedEigenvalues H i - 2) ≤ s} := by
  have hN : 0 < (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos N)) _
  have h := hG.measureReal_comp_eigenvalues_gaussianEnsemble_one_mem_of_goeMatrix
    (F := fun x ↦ ⨆ i, x i) (.iSup measurable_pi_apply) (fun σ x ↦ σ.surjective.iSup_comp x)
    (measurableSet_Iic (a := s / (N : ℝ) ^ (2 / 3 : ℝ) + 2))
  simpa only [← le_div_iff₀' hN, sub_le_iff_le_add, mem_Iic,
    ciSup_le_iff (finite_range _).bddAbove] using h

/-- **The Tracy–Widom limit of the largest GOE eigenvalue** (Tracy–Widom;
Anderson–Guionnet–Zeitouni, Theorem 3.1.7). The probability that every eigenvalue `λᵢ` of the GOE
of size `N = n + 1` satisfies `N^{2/3} (λᵢ - 2) ≤ s` tends to `F₁(s)`. -/
theorem tendsto_measureReal_goeMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomOne (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (goeMeasure (n + 1)).real {H | ∀ i, ((n : ℝ) + 1) ^ (2 / 3 : ℝ) *
      (orderedEigenvalues H i - 2) ≤ s}) atTop (𝓝 (tracyWidomOne s)) := by
  refine (tendsto_edgeDistribution s).congr fun n ↦ ?_
  simpa only [edgeDistribution, Nat.cast_succ] using
    measureReal_edge_iSup_eigenvalues_le (N := n + 1) HasLaw.id.goeMatrix_goeMeasure s

/-- **The Tracy–Widom limit of the largest GOE eigenvalue, for matrices** (Tracy–Widom;
Anderson–Guionnet–Zeitouni, Theorem 3.1.7). Let `G n`, on a probability space `Ω n` that may depend
on `n`, be random arrays for which the matrices `goeMatrix (n + 1) (G n)` have the GOE law. This
holds if the coordinates of `G n` are independent standard Gaussians
(`ProbabilityTheory.HasLaw.goeMatrix_goeMeasure`), and only those on and above the diagonal matter.
Then the largest eigenvalue `λ_max` of `gaussianEnsemble 1 (n + 1) (G n)` satisfies
`P(N^{2/3} (λ_max - 2) ≤ s) → F₁(s)` for every `s`, where `N = n + 1`. -/
theorem tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_tracyWidomOne
    (hG : ∀ n, HasLaw (fun ω ↦ goeMatrix (n + 1) (G n ω)) (goeMeasure (n + 1)) (P n)) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ((n : ℝ) + 1) ^ (2 / 3 : ℝ) *
        ((⨆ i, (isHermitian_gaussianEnsemble 1 (n + 1) (G n ω)).eigenvalues i) - 2) ≤ s})
      atTop (𝓝 (tracyWidomOne s)) := by
  refine (tendsto_measureReal_goeMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomOne
    s).congr fun n ↦ ?_
  simpa only [Nat.cast_succ] using (measureReal_edge_iSup_eigenvalues_le (hG n) s).symm

/-- **The Tracy–Widom limit of the largest GOE eigenvalue, for a solution of the Painlevé II
equation** (Anderson–Guionnet–Zeitouni, Theorem 3.1.7). Let the matrices `goeMatrix (n + 1) (G n)`
have the GOE law, and let `q` solve `q'' = x q + 2 q³` on `(s, ∞)` with `q(x) ~ Ai(x)` as `x → ∞`.
Then the largest eigenvalue of the GOE of size `N = n + 1` satisfies
`P(N^{2/3} (λ_max - 2) ≤ s) → √F₂(s) exp(-½ ∫ₛ^∞ q(x) dx)`. Such a `q` agrees on `(s, ∞)` with the
Hastings–McLeod function (`TauCeti.eqOn_hastingsMcLeod`). -/
theorem tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_of_painleveII
    (hG : ∀ n, HasLaw (fun ω ↦ goeMatrix (n + 1) (G n ω)) (goeMeasure (n + 1)) (P n))
    {q q' : ℝ → ℝ} {s : ℝ} (hq : ∀ x ∈ Ioi s, HasDerivAt q (q' x) x)
    (hq' : ∀ x ∈ Ioi s, HasDerivAt q' (x * q x + 2 * q x ^ 3) x) (hAi : q ~[atTop] Real.airyAi) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ((n : ℝ) + 1) ^ (2 / 3 : ℝ) *
        ((⨆ i, (isHermitian_gaussianEnsemble 1 (n + 1) (G n ω)).eigenvalues i) - 2) ≤ s})
      atTop (𝓝 (√(tracyWidomTwo s) * Real.exp (-(1 / 2) * ∫ x in Ioi s, q x))) := by
  have h : EqOn q hastingsMcLeod (Ioi s) :=
    eqOn_hastingsMcLeod (fun x hx ↦ (hq x hx).differentiableAt) (fun x hx ↦
      (hq' x hx).congr_of_eventuallyEq <| eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
        (hq y hy).deriv) hAi
  rw [setIntegral_congr_fun measurableSet_Ioi h, ← tracyWidomOne_def]
  exact tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_tracyWidomOne hG s

end TauCeti.Probability

namespace TauCeti

open TauCeti.Probability

/-! ### The Tracy–Widom law of the GOE -/

/-- `F₁` is nondecreasing, as a limit of distribution functions. -/
private theorem monotone_tracyWidomOne : Monotone tracyWidomOne := fun s t h ↦
  le_of_tendsto_of_tendsto' (tendsto_edgeDistribution s) (tendsto_edgeDistribution t)
    fun _ ↦ monotone_edgeDistribution _ h

/-- `∫ₛ^∞ q(x)² dx + q(s) ≥ 0`, as this is twice the logarithmic derivative of `F₁`. -/
theorem airyResolventDiag_add_hastingsMcLeod_nonneg (s : ℝ) :
    0 ≤ airyResolventDiag s + hastingsMcLeod s := by
  have h := (hasDerivAt_tracyWidomOne s).nonneg_of_monotone monotone_tracyWidomOne
  rw [← airyResolventDiag_eq_integral] at h
  linarith [(mul_nonneg_iff_of_pos_left (tracyWidomOne_pos s)).1 h]

/-- The GOE Tracy–Widom distribution function is strictly increasing. -/
theorem strictMono_tracyWidomOne : StrictMono tracyWidomOne := fun s t h ↦ by
  refine (monotone_tracyWidomOne h.le).lt_of_ne fun hst ↦ ?_
  have hIoo {x : ℝ} (hx : x ∈ Ioo s t) {p : ℝ → Prop} (hp : ∀ y ∈ Ioo s t, p y) :
      ∀ᶠ y in 𝓝 x, p y := eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hp
  -- Otherwise `F₁` is constant on `[s, t]`, so `q = -r` on `(s, t)`, where `r' = -q²`.
  have hq (x : ℝ) (hx : x ∈ Ioo s t) : hastingsMcLeod x = -airyResolventDiag x := by
    have hc : (fun x ↦ Real.log (tracyWidomOne x)) =ᶠ[𝓝 x] fun _ ↦ Real.log (tracyWidomOne s) :=
      hIoo hx fun y hy ↦ congrArg Real.log <| le_antisymm
        ((monotone_tracyWidomOne hy.2.le).trans_eq hst.symm) (monotone_tracyWidomOne hy.1.le)
    linarith [(hasDerivAt_log_tracyWidomOne x).unique
      ((hasDerivAt_const x _).congr_of_eventuallyEq hc)]
  -- Hence `q' = q²` and `q'' = 2 q³` there, so `x q(x) = 0` by the Painlevé II equation.
  have hq' (x : ℝ) (hx : x ∈ Ioo s t) : deriv hastingsMcLeod x = hastingsMcLeod x ^ 2 := by
    rw [((hasDerivAt_airyResolventDiag x).fun_neg.congr_of_eventuallyEq (hIoo hx hq)).deriv,
      neg_neg]
  have h0 (x : ℝ) (hx : x ∈ Ioo s t) : x = 0 := by
    have h := (hasDerivAt_deriv_hastingsMcLeod x).unique
      (((differentiable_hastingsMcLeod x).hasDerivAt.fun_pow 2).congr_of_eventuallyEq
        (hIoo hx hq'))
    rw [hq' x hx] at h
    have hx0 : x * hastingsMcLeod x = 0 := by linear_combination h
    exact (mul_eq_zero.1 hx0).resolve_right fun hx1 ↦
      (airyResolventDiag_pos x).ne' (by linarith [hq x hx])
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 h
  obtain ⟨y, hy⟩ := nonempty_Ioo.2 hx.2
  exact hy.1.ne ((h0 x hx).trans (h0 y ⟨hx.1.trans hy.1, hy.2⟩).symm)

/-- The GOE Tracy–Widom distribution function is less than `1`. -/
theorem tracyWidomOne_lt_one (s : ℝ) : tracyWidomOne s < 1 :=
  (strictMono_tracyWidomOne (lt_add_one s)).trans_le
    (monotone_tracyWidomOne.ge_of_tendsto tendsto_tracyWidomOne_atTop _)

/-- An exponential bound for the lower tail of `F₁`: for `s ≤ a` and `r = ∫ₐ^∞ q(x)² dx`,
`F₁(s) ≤ F₁(a) exp(¼ + r (s - a) / 4)`. -/
theorem tracyWidomOne_le_mul_exp {a s : ℝ} (hs : s ≤ a) :
    tracyWidomOne s ≤ tracyWidomOne a * Real.exp (1 / 4 + airyResolventDiag a * (s - a) / 4) := by
  set r := airyResolventDiag
  have hr (x : ℝ) : 0 < r x := airyResolventDiag_pos x
  have hanti : Antitone r :=
    antitone_of_hasDerivAt_nonpos hasDerivAt_airyResolventDiag fun s ↦ neg_nonpos.2 (sq_nonneg _)
  -- `r(a) (1 / r(x) - x) / 4 + log F₁(x)` is nondecreasing on `(-∞, a]`: its derivative is
  -- nonnegative, since `0 ≤ r + q` and `r(a) ≤ r(x)`.
  have hg (x : ℝ) : HasDerivAt (fun x ↦ r a / 4 * ((r x)⁻¹ - x) + Real.log (tracyWidomOne x))
      (r a / 4 * (hastingsMcLeod x ^ 2 / r x ^ 2 - 1) + (r x + hastingsMcLeod x) / 2) x :=
    ((((hasDerivAt_airyResolventDiag x).fun_inv (hr x).ne').fun_sub (hasDerivAt_id' x)).const_mul
      _).fun_add (hasDerivAt_log_tracyWidomOne x) |>.congr_deriv (by ring)
  have hg0 (x : ℝ) (hx : x ≤ a) :
      0 ≤ r a / 4 * (hastingsMcLeod x ^ 2 / r x ^ 2 - 1) + (r x + hastingsMcLeod x) / 2 := by
    have h1 := airyResolventDiag_add_hastingsMcLeod_nonneg x
    calc
      0 ≤ r a / 4 * ((r x + hastingsMcLeod x) / r x) ^ 2 +
          (r x + hastingsMcLeod x) / 2 * (1 - r a / r x) :=
        add_nonneg (mul_nonneg (by linarith [hr a]) (sq_nonneg _)) (mul_nonneg (by linarith)
          (sub_nonneg.2 ((div_le_one (hr x)).2 (hanti hx))))
      _ = _ := by
        field_simp [(hr x).ne']
        ring
  have h := monotoneOn_of_hasDerivAt_nonneg (convex_Iic a) (fun x _ ↦ hg x)
    (fun x hx ↦ hg0 x (interior_subset hx)) hs self_mem_Iic hs
  rw [← Real.log_le_log_iff (tracyWidomOne_pos s) (mul_pos (tracyWidomOne_pos a) (Real.exp_pos _)),
    Real.log_mul (tracyWidomOne_pos a).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith [mul_inv_cancel₀ (hr a).ne', mul_pos (hr a) (inv_pos.2 (hr s))]

/-- **The GOE Tracy–Widom distribution function tends to `0` at `-∞`.** -/
theorem tendsto_tracyWidomOne_atBot : Tendsto tracyWidomOne atBot (𝓝 0) := by
  have h : Tendsto (fun s ↦ tracyWidomOne 0 *
      Real.exp (1 / 4 + airyResolventDiag 0 * s / 4)) atBot (𝓝 (tracyWidomOne 0 * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ ((tendsto_id.const_mul_atBot
        (airyResolventDiag_pos 0)).atBot_div_const (by norm_num)))).const_mul _
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun s ↦
    (tracyWidomOne_pos s).le) ((eventually_le_atBot 0).mono fun s hs ↦ by
    simpa only [sub_zero] using tracyWidomOne_le_mul_exp hs)

/-- **The GOE Tracy–Widom law**: the probability measure on `ℝ` whose distribution function is
`F₁` (`TauCeti.cdf_tracyWidomOneMeasure`). It is the limit in distribution of the edge-rescaled
largest GOE eigenvalue `N^{2/3} (λ_max - 2)`. -/
def tracyWidomOneMeasure : Measure ℝ :=
  (⟨tracyWidomOne, monotone_tracyWidomOne,
    fun _ ↦ continuous_tracyWidomOne.continuousWithinAt⟩ : StieltjesFunction ℝ).measure

/-- **The distribution function of the GOE Tracy–Widom law is `F₁`.** -/
@[simp]
theorem cdf_tracyWidomOneMeasure (s : ℝ) : cdf tracyWidomOneMeasure s = tracyWidomOne s :=
  congr_fun (congr_arg _ (cdf_measure_stieltjesFunction _ tendsto_tracyWidomOne_atBot
    tendsto_tracyWidomOne_atTop)) s

instance isProbabilityMeasure_tracyWidomOneMeasure : IsProbabilityMeasure tracyWidomOneMeasure :=
  StieltjesFunction.isProbabilityMeasure _ tendsto_tracyWidomOne_atBot tendsto_tracyWidomOne_atTop

end TauCeti

namespace TauCeti.Probability

/-- **The largest GOE eigenvalue converges in distribution to the Tracy–Widom law** (Tracy–Widom;
Anderson–Guionnet–Zeitouni, Theorem 3.1.7). Let `G n`, on a probability space `Ω n` that may
depend on `n`, be random arrays for which the matrices `goeMatrix (n + 1) (G n)` have the GOE law,
for example arrays of independent standard Gaussians
(`ProbabilityTheory.HasLaw.goeMatrix_goeMeasure`). Then `N^{2/3} (λ_max - 2)`, for the largest
eigenvalue `λ_max` of `gaussianEnsemble 1 (n + 1) (G n)` and `N = n + 1`, converges in distribution
to `TauCeti.tracyWidomOneMeasure`. -/
theorem tendstoInDistribution_mul_iSup_eigenvalues_gaussianEnsemble_sub_tracyWidomOneMeasure
    [∀ n, IsProbabilityMeasure (P n)]
    (hG : ∀ n, HasLaw (fun ω ↦ goeMatrix (n + 1) (G n ω)) (goeMeasure (n + 1)) (P n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ ((n : ℝ) + 1) ^ (2 / 3 : ℝ) *
        ((⨆ i, (isHermitian_gaussianEnsemble 1 (n + 1) (G n ω)).eigenvalues i) - 2))
      atTop id P tracyWidomOneMeasure := by
  have hX (n : ℕ) : AEMeasurable (fun ω ↦ ((n : ℝ) + 1) ^ (2 / 3 : ℝ) *
      ((⨆ i, (isHermitian_gaussianEnsemble 1 (n + 1) (G n ω)).eigenvalues i) - 2)) (P n) := by
    simp only [iSup_eigenvalues_gaussianEnsemble_one_eq_iSup_orderedEigenvalues_goeMatrix]
    have h : Measurable fun x : Fin (n + 1) → ℝ ↦ ⨆ i, x i := .iSup measurable_pi_apply
    exact (((h.comp continuous_orderedEigenvalues.measurable).comp_aemeasurable
      (hG n).aemeasurable).sub_const 2).const_mul _
  refine TendstoInDistribution.of_tendsto_cdf hX aemeasurable_id fun s ↦ ?_
  rw [Measure.map_id, cdf_tracyWidomOneMeasure]
  exact (tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_tracyWidomOne hG
    s).congr fun n ↦ (Measure.cdf_map (P n) _ (hX n) s).symm

end TauCeti.Probability
