import Mathlib

/-!
# The weak Birch–Swinnerton-Dyer conjecture: statement, and continuations of an L-series

The statement is the one of Tau Ceti (`WeierstrassCurve.WeakBirchSwinnertonDyer`, in the
formulation of D. Loeffler: the continuation is asserted, and the order of vanishing is required of
every continuation). Tau Ceti is on a later Lean than this library, so its two definitions are
copied here, in the namespace `WeakBSD`:

* `WeakBSD.IsContinuationOn` is `LSeries.IsContinuationOn`
  (`TauCeti/NumberTheory/LSeries/Continuation.lean`);
* `WeakBSD.WeakBirchSwinnertonDyer` is `WeierstrassCurve.WeakBirchSwinnertonDyer`
  (`TauCeti/AlgebraicGeometry/EllipticCurve/BirchSwinnertonDyer/Statement.lean`),

both from `TauCetiProject/TauCeti`, commit `fec2c299`, Apache License 2.0. The field names, their
order and their statements are unchanged.

`WeakBSD.continuation_of_entire`: an entire function that equals the L-series on some right
half-plane is a continuation on the whole plane, and every continuation on a connected open set
containing `1` has the same order of vanishing at `1`.
-/

set_option autoImplicit false

open Complex Topology

namespace WeakBSD

/-- `F` is an analytic continuation of the L-series `LSeries a` to `U`.
Copied from Tau Ceti (`LSeries.IsContinuationOn`, `TauCeti/NumberTheory/LSeries/Continuation.lean`,
commit `fec2c299`, Apache 2.0). -/
structure IsContinuationOn (a : ℕ → ℂ) (F : ℂ → ℂ) (U : Set ℂ) : Prop where
  /-- The domain of the continuation is open. -/
  isOpen : IsOpen U
  /-- The domain of the continuation is connected. -/
  isPreconnected : IsPreconnected U
  /-- The continuation is analytic on its domain. -/
  analyticOnNhd : AnalyticOnNhd ℂ F U
  /-- The domain meets the half-plane of absolute convergence. -/
  exists_mem_abscissaOfAbsConv_lt_re : ∃ s ∈ U, LSeries.abscissaOfAbsConv a < s.re
  /-- The continuation agrees with the series on the half-plane of absolute convergence. -/
  eq_LSeries : ∀ ⦃s⦄, s ∈ U → LSeries.abscissaOfAbsConv a < s.re → F s = LSeries a s

/-- The half-plane of absolute convergence is open. -/
theorem isOpen_halfPlane (a : ℕ → ℂ) : IsOpen {z : ℂ | LSeries.abscissaOfAbsConv a < z.re} :=
  isOpen_lt continuous_const (continuous_coe_real_ereal.comp Complex.continuous_re)

/-- The half-plane of absolute convergence is connected. -/
theorem isPreconnected_halfPlane (a : ℕ → ℂ) :
    IsPreconnected {z : ℂ | LSeries.abscissaOfAbsConv a < z.re} := by
  apply Convex.isPreconnected
  intro z hz w hw t u ht hu htu
  simp only [Set.mem_ofPred_eq] at hz hw ⊢
  have hre : (t • z + u • w).re = t * z.re + u * w.re := by simp
  rw [hre]
  have ht' : t = 1 - u := by linarith
  have hu' : u = 1 - t := by linarith
  rcases le_total z.re w.re with h | h
  · refine lt_of_lt_of_le hz ?_
    have h1 : z.re ≤ t * z.re + u * w.re := by
      rw [ht']
      nlinarith [mul_nonneg hu (sub_nonneg.2 h)]
    exact_mod_cast h1
  · refine lt_of_lt_of_le hw ?_
    have h1 : w.re ≤ t * z.re + u * w.re := by
      rw [hu']
      nlinarith [mul_nonneg ht (sub_nonneg.2 h)]
    exact_mod_cast h1

/-- A real number in the half-plane of absolute convergence and to the right of `c`. -/
theorem exists_real_gt {a : ℕ → ℂ} (habs : LSeries.abscissaOfAbsConv a < ⊤) (c : ℝ) :
    ∃ x : ℝ, LSeries.abscissaOfAbsConv a < x ∧ c < x := by
  obtain ⟨y, hy, -⟩ := EReal.lt_iff_exists_real_btwn.mp habs
  refine ⟨max y (c + 1), lt_of_lt_of_le hy ?_, lt_of_lt_of_le (lt_add_one c) (le_max_right _ _)⟩
  exact_mod_cast le_max_left y (c + 1)

/-- An entire function that equals the L-series far to the right equals it on the whole
half-plane of absolute convergence. -/
theorem eq_LSeries_of_entire {a : ℕ → ℂ} {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℝ}
    (hFa : ∀ s : ℂ, c < s.re → F s = LSeries a s) (habs : LSeries.abscissaOfAbsConv a < ⊤)
    {s : ℂ} (hs : LSeries.abscissaOfAbsConv a < s.re) : F s = LSeries a s := by
  obtain ⟨x, hx, hcx⟩ := exists_real_gt habs c
  have hz₀ : (x : ℂ) ∈ {z : ℂ | LSeries.abscissaOfAbsConv a < z.re} := by
    simpa using hx
  have hev : F =ᶠ[𝓝 (x : ℂ)] LSeries a := by
    have ho : IsOpen {z : ℂ | c < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show c < ((x : ℂ)).re by simpa using hcx)] with z hz
    exact hFa z hz
  have hFan : AnalyticOnNhd ℂ F {z : ℂ | LSeries.abscissaOfAbsConv a < z.re} :=
    fun z _ => hF.analyticAt z
  exact hFan.eqOn_of_preconnected_of_eventuallyEq (LSeries_analyticOnNhd a)
    (isPreconnected_halfPlane a) hz₀ hev hs

/-- An entire function equal to the L-series far to the right is a continuation in the sense of
`IsContinuationOn`, on the whole plane, and every other continuation on a domain containing `1`
has the same order of vanishing at `1`. -/
theorem continuation_of_entire {a : ℕ → ℂ} {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℝ}
    (hFa : ∀ s : ℂ, c < s.re → F s = LSeries a s) (habs : LSeries.abscissaOfAbsConv a < ⊤) :
    IsContinuationOn a F Set.univ ∧
    ∀ ⦃G : ℂ → ℂ⦄ ⦃U : Set ℂ⦄, IsContinuationOn a G U → 1 ∈ U →
      analyticOrderAt G 1 = analyticOrderAt F 1 := by
  refine ⟨⟨isOpen_univ, isPreconnected_univ, fun z _ => hF.analyticAt z, ?_,
    fun s _ hs => eq_LSeries_of_entire hF hFa habs hs⟩, ?_⟩
  · obtain ⟨x, hx, -⟩ := exists_real_gt habs c
    exact ⟨(x : ℂ), Set.mem_univ _, by simpa using hx⟩
  · intro G U hG h1
    obtain ⟨s₀, hs₀U, hs₀⟩ := hG.exists_mem_abscissaOfAbsConv_lt_re
    have hev : G =ᶠ[𝓝 s₀] F := by
      have hopen : IsOpen (U ∩ {z : ℂ | LSeries.abscissaOfAbsConv a < z.re}) :=
        hG.isOpen.inter (isOpen_halfPlane a)
      filter_upwards [hopen.mem_nhds ⟨hs₀U, hs₀⟩] with z hz
      rw [hG.eq_LSeries hz.1 hz.2, eq_LSeries_of_entire hF hFa habs hz.2]
    have hEq : Set.EqOn G F U :=
      hG.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hF.analyticAt z)
        hG.isPreconnected hs₀U hev
    have h1ev : G =ᶠ[𝓝 1] F := hEq.eventuallyEq_of_mem (hG.isOpen.mem_nhds h1)
    exact analyticOrderAt_congr h1ev

/-- The weak Birch–Swinnerton-Dyer conjecture for an elliptic curve over `ℚ`.
Copied from Tau Ceti (`WeierstrassCurve.WeakBirchSwinnertonDyer`,
`TauCeti/AlgebraicGeometry/EllipticCurve/BirchSwinnertonDyer/Statement.lean`, commit `fec2c299`,
Apache 2.0), with `IsContinuationOn` above in place of `LSeries.IsContinuationOn`. -/
structure WeakBirchSwinnertonDyer (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop where
  /-- The `L`-series has an analytic continuation to a connected open set containing `s = 1`. -/
  exists_isContinuationOn : ∃ (F : ℂ → ℂ) (U : Set ℂ),
    IsContinuationOn ((↑) ∘ E.LFunction) F U ∧ 1 ∈ U
  /-- The order of vanishing of the `L`-function at `s = 1` is the rank of `E(ℚ)`. -/
  analyticOrderAt_eq_finrank : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
    IsContinuationOn ((↑) ∘ E.LFunction) F U → 1 ∈ U →
      analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point

/-- Mathlib's `WeierstrassCurve.LSeries` is the L-series of the coefficients used above. -/
theorem lseries_eq (E : WeierstrassCurve ℚ) (s : ℂ) :
    E.LSeries s = LSeries ((↑) ∘ E.LFunction) s := rfl

end WeakBSD
