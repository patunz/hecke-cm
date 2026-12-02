import HeckeCM.BsdFive
import HeckeCM.WeakBsdStatement
import HeckeCM.FinrankGenerator

/-!
# The weak Birch–Swinnerton-Dyer conjecture for `y² = x³ − 25x`

`CMPoints.weakBirchSwinnertonDyer_curve_five`: the curve `C_5 : y² = x³ − 25x` satisfies the weak
Birch–Swinnerton-Dyer conjecture in the form of `WeakBSD.WeakBirchSwinnertonDyer` (the statement of
Tau Ceti, see `WeakBsdStatement.lean`): its L-series has an analytic continuation to a connected
open set containing `1`, and every such continuation vanishes at `1` to order `1`, the rank of
`C_5(ℚ)`.

Everything is in `BsdFive.lean` already; this file matches the statements:

* the entire continuation (`heckeContinuation`) is a continuation in the sense of
  `WeakBSD.IsContinuationOn`, and every other continuation has the same order at `1`
  (`WeakBSD.continuation_of_entire`); the coefficient bound `|aₙ| ≤ (7/6) n` gives a finite
  abscissa of absolute convergence;
* the order is one (`analyticOrderAt_curve_five`);
* `C_5(ℚ) = ℤ P ⊕ (2-torsion)` (`BSD.exists_generator_curve_five`) has rank one
  (`WeakBSD.finrank_eq_one_of_generator`).
-/

set_option autoImplicit false

open WeakBSD

namespace CMPoints

/-- `C_5 : y² = x³ − 25x`. -/
abbrev curveFive : WeierstrassCurve ℚ := ⟨0, 0, 0, -((5 : ℕ) : ℚ) ^ 2, 0⟩

instance isElliptic_curveFive : curveFive.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.2 ?_⟩
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- The L-series of `C_5` converges absolutely somewhere. -/
theorem abscissaOfAbsConv_curveFive_lt_top :
    LSeries.abscissaOfAbsConv ((↑) ∘ curveFive.LFunction) < ⊤ := by
  have h : LSeries.abscissaOfAbsConv ((↑) ∘ curveFive.LFunction) ≤ ((1 : ℝ) + 1 : ℝ) := by
    refine LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨7 / 6, fun n _ => ?_⟩
    rw [Real.rpow_one]
    exact norm_curveCoeff_five_le n
  exact lt_of_le_of_lt h (EReal.coe_lt_top _)

/-- **The weak Birch–Swinnerton-Dyer conjecture holds for `y² = x³ − 25x`.** -/
theorem weakBirchSwinnertonDyer_curve_five : WeakBirchSwinnertonDyer curveFive := by
  obtain ⟨F, hF⟩ := heckeContinuation 5 (by norm_num)
  have hFa : ∀ s : ℂ, (3 / 2 : ℝ) < s.re → F s = LSeries ((↑) ∘ curveFive.LFunction) s :=
    fun s hs => hF.2 s hs
  obtain ⟨hcont, huniq⟩ := continuation_of_entire hF.1 hFa abscissaOfAbsConv_curveFive_lt_top
  have hord : analyticOrderAt F 1 = 1 := analyticOrderAt_curve_five F hF
  have hrank : Module.finrank ℤ curveFive.toAffine.Point = 1 := by
    obtain ⟨P, hP, hgen⟩ := BSD.exists_generator_curve_five
    exact finrank_eq_one_of_generator P hP hgen
  refine ⟨⟨F, Set.univ, hcont, Set.mem_univ _⟩, fun G U hG h1 => ?_⟩
  rw [huniq hG h1, hord, hrank]
  rfl

end CMPoints
