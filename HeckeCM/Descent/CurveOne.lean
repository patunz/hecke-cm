import HeckeCM.Descent.WeakMordellWeil
import HeckeCM.InfiniteOrder

/-!
# `y² = x³ − x` has exactly four rational points

Mathlib only. Let `E : y² = (x + 1) x (x − 1)` over `ℚ`.

* `descentClass_eq_of_codeOne_eq`: for points with `y ≠ 0`, the 2-descent
  invariant is determined by two bits (the sign of `x` and the parity of
  `v₂(x + 1)`), because `x + 1 > 0`, `x` and `x − 1` have the same sign, and
  `v₂(x)` is even;
* `card_quotient_one_le`: so, if there is a point of infinite order,
  `E(ℚ) / 2E(ℚ)` has at most 4 elements;
* `eight_le_card_quotient`: in a finitely generated abelian group with four
  points killed by `2` and an element of infinite order, the index of `2G` is at
  least 8;
* `isOfFinAddOrder_one`: hence every rational point has finite order;
* `card_point_curve_one`: the points are `O, (0, 0), (1, 0), (−1, 0)`.

This is Fermat's theorem that 1 is not a congruent number, in the language of
the curve.
-/

set_option autoImplicit false

open WeierstrassCurve Affine Affine.Point

namespace BSD

namespace One

/-! ## Parities in `ZMod 2` -/

lemma zmod_two_cast_eq_zero {n : ℤ} (h : Even n) : ((n : ℤ) : ZMod 2) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).2 (even_iff_two_dvd.1 h)

/-! ## The bad primes -/

lemma mem_badPrimes {p : ℕ} (hp : p ∈ badPrimes (-1) 0 1) : p.Prime ∧ p = 2 := by
  have e1 : ((-1 : ℚ) - 0).num.natAbs * ((-1 : ℚ) - 0).den = 1 := by
    rw [show ((-1 : ℚ) - 0) = ((-1 : ℤ) : ℚ) by norm_num, Rat.num_intCast, Rat.den_intCast]
    rfl
  have e2 : ((-1 : ℚ) - 1).num.natAbs * ((-1 : ℚ) - 1).den = 2 := by
    rw [show ((-1 : ℚ) - 1) = ((-2 : ℤ) : ℚ) by norm_num, Rat.num_intCast, Rat.den_intCast]
    rfl
  have e3 : ((0 : ℚ) - 1).num.natAbs * ((0 : ℚ) - 1).den = 1 := by
    rw [show ((0 : ℚ) - 1) = ((-1 : ℤ) : ℚ) by norm_num, Rat.num_intCast, Rat.den_intCast]
    rfl
  simp only [badPrimes, ratPrimes, Finset.mem_union, e1, e2, e3, Nat.mem_primeFactors] at hp
  rcases hp with (⟨hp, hd, -⟩ | ⟨hp, hd, -⟩) | ⟨hp, hd, -⟩
  · exact absurd (Nat.dvd_one.1 hd) hp.ne_one
  · exact ⟨hp, (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd⟩
  · exact absurd (Nat.dvd_one.1 hd) hp.ne_one

/-! ## Local facts at a point with `y ≠ 0` -/

section Point

variable {x y : ℚ}

/-- `x + 1 > 0`, and `x`, `x − 1` have the same sign. -/
lemma pos_and_sign (hE : y ^ 2 = (x - (-1)) * (x - 0) * (x - 1)) (hy : y ≠ 0) :
    0 < x - (-1) ∧ (0 < x - 0 ↔ 0 < x - 1) := by
  have hpos : 0 < (x - (-1)) * (x - 0) * (x - 1) := by
    rw [← hE]
    positivity
  have ha : 0 < x - (-1) := by
    by_contra h
    have h1 : x - (-1) ≤ 0 := not_lt.1 h
    have h2 : x - 0 ≤ 0 := by linarith
    have h3 : x - 1 ≤ 0 := by linarith
    have h4 : 0 ≤ (x - (-1)) * (x - 0) := mul_nonneg_of_nonpos_of_nonpos h1 h2
    have h5 := mul_nonpos_of_nonneg_of_nonpos h4 h3
    linarith
  refine ⟨ha, ⟨fun hb => ?_, fun hc => by linarith⟩⟩
  by_contra h
  have h3 : x - 1 ≤ 0 := not_lt.1 h
  have h4 : 0 ≤ (x - (-1)) * (x - 0) := mul_nonneg ha.le hb.le
  have h5 := mul_nonpos_of_nonneg_of_nonpos h4 h3
  linarith

lemma ne_zero_of_point (hE : y ^ 2 = (x - (-1)) * (x - 0) * (x - 1)) (hy : y ≠ 0) :
    x - (-1) ≠ 0 ∧ x - 0 ≠ 0 ∧ x - 1 ≠ 0 := by
  have hp : (x - (-1)) * (x - 0) * (x - 1) ≠ 0 := by
    rw [← hE]
    exact pow_ne_zero 2 hy
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hp), right_ne_zero_of_mul (left_ne_zero_of_mul hp),
    right_ne_zero_of_mul hp⟩

/-- The valuations of `x` are even at every prime: the root `0` differs from the
other two roots by units. -/
lemma even_padicValRat_b (hE : y ^ 2 = (x - (-1)) * (x - 0) * (x - 1)) (hy : y ≠ 0) {p : ℕ}
    (hp : p.Prime) : Even (padicValRat p (x - 0)) := by
  haveI := Fact.mk hp
  have hE' : y ^ 2 = (x - 0) * (x - (-1)) * (x - 1) := by
    rw [hE]
    ring
  refine even_padicValRat_sub_root hE' hy hp (by norm_num) (by norm_num) ?_ ?_
  · rw [show (0 : ℚ) - (-1) = 1 by norm_num, padicValRat.one]
  · rw [show (0 : ℚ) - 1 = -1 by norm_num, padicValRat.neg, padicValRat.one]

/-- The profile of a point with `y ≠ 0`. -/
lemma profile (hE : y ^ 2 = (x - (-1)) * (x - 0) * (x - 1)) (hy : y ≠ 0) :
    0 < x - (-1) ∧ ((0 < x - 1) ↔ (0 < x - 0)) ∧
      ((padicValRat 2 (x - 0) : ℤ) : ZMod 2) = 0 ∧
      ∀ p : ℕ, p.Prime → ((padicValRat p (x - 1) : ℤ) : ZMod 2) =
        ((padicValRat p (x - (-1)) : ℤ) : ZMod 2) + ((padicValRat p (x - 0) : ℤ) : ZMod 2) := by
  obtain ⟨ha, hsign⟩ := pos_and_sign hE hy
  obtain ⟨ha0, hb0, hc0⟩ := ne_zero_of_point hE hy
  refine ⟨ha, hsign.symm, ?_, ?_⟩
  · exact zmod_two_cast_eq_zero (even_padicValRat_b hE hy Nat.prime_two)
  · intro p hp
    haveI := Fact.mk hp
    have hv := congrArg (padicValRat p) hE
    rw [padicValRat.pow, padicValRat.mul (mul_ne_zero ha0 hb0) hc0, padicValRat.mul ha0 hb0] at hv
    have hev : Even (padicValRat p (x - (-1)) + padicValRat p (x - 0) + padicValRat p (x - 1)) :=
      ⟨padicValRat p y, by rw [← hv]; push_cast; ring⟩
    have h0 := zmod_two_cast_eq_zero hev
    push_cast at h0
    have hneg : ((padicValRat p (x - 1) : ℤ) : ZMod 2) =
        -(((padicValRat p (x - (-1)) : ℤ) : ZMod 2) + ((padicValRat p (x - 0) : ℤ) : ZMod 2)) := by
      linear_combination h0
    rw [hneg, ZMod.neg_eq_self_mod_two]

end Point

/-! ## The two bits -/

/-- The sign of `x` and the parity of `v₂(x + 1)`. -/
noncomputable def codeOne (P : (ratCurve (-1) 0 1).toAffine.Point) : Bool × ZMod 2 :=
  (decide (0 < pointX P - 0), ((padicValRat 2 (pointX P - (-1)) : ℤ) : ZMod 2))

lemma sqClass_eq {S : Finset ℕ} {a b : ℚ} (hs : 0 < a ↔ 0 < b)
    (hv : ∀ p ∈ S, ((padicValRat p a : ℤ) : ZMod 2) = ((padicValRat p b : ℤ) : ZMod 2)) :
    sqClass S a = sqClass S b := by
  simp only [sqClass, Prod.mk.injEq]
  exact ⟨decide_eq_decide.2 hs, funext fun p => hv p.1 p.2⟩

/-- **Two bits determine the descent invariant.** -/
theorem descentClass_eq_of_codeOne_eq {P Q : (ratCurve (-1) 0 1).toAffine.Point}
    (hP : pointY P ≠ 0) (hQ : pointY Q ≠ 0) (h : codeOne P = codeOne Q) :
    descentClass (-1) 0 1 P = descentClass (-1) 0 1 Q := by
  rcases P with _ | ⟨x1, y1, h1⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x2, y2, h2⟩
  · exact absurd rfl hQ
  change y1 ≠ 0 at hP
  change y2 ≠ 0 at hQ
  have hE1 := (twoTorsionCurve_equation ..).1 h1.1
  have hE2 := (twoTorsionCurve_equation ..).1 h2.1
  obtain ⟨a1, s1, b1, c1⟩ := profile hE1 hP
  obtain ⟨a2, s2, b2, c2⟩ := profile hE2 hQ
  have h' : (decide (0 < x1 - 0), ((padicValRat 2 (x1 - (-1)) : ℤ) : ZMod 2)) =
      (decide (0 < x2 - 0), ((padicValRat 2 (x2 - (-1)) : ℤ) : ZMod 2)) := h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hσ', hε⟩ := h'
  have hσ : 0 < x1 - 0 ↔ 0 < x2 - 0 := decide_eq_decide.1 hσ'
  have hA : ∀ p ∈ badPrimes (-1) 0 1, ((padicValRat p (x1 - (-1)) : ℤ) : ZMod 2) =
      ((padicValRat p (x2 - (-1)) : ℤ) : ZMod 2) := by
    intro p hp
    obtain ⟨-, rfl⟩ := mem_badPrimes hp
    exact hε
  have hB : ∀ p ∈ badPrimes (-1) 0 1, ((padicValRat p (x1 - 0) : ℤ) : ZMod 2) =
      ((padicValRat p (x2 - 0) : ℤ) : ZMod 2) := by
    intro p hp
    obtain ⟨-, rfl⟩ := mem_badPrimes hp
    rw [b1, b2]
  have hC : ∀ p ∈ badPrimes (-1) 0 1, ((padicValRat p (x1 - 1) : ℤ) : ZMod 2) =
      ((padicValRat p (x2 - 1) : ℤ) : ZMod 2) := by
    intro p hp
    rw [c1 p (mem_badPrimes hp).1, c2 p (mem_badPrimes hp).1, hA p hp, hB p hp]
  show (sqClass (badPrimes (-1) 0 1) (x1 - (-1)), sqClass (badPrimes (-1) 0 1) (x1 - 0),
      sqClass (badPrimes (-1) 0 1) (x1 - 1)) =
    (sqClass (badPrimes (-1) 0 1) (x2 - (-1)), sqClass (badPrimes (-1) 0 1) (x2 - 0),
      sqClass (badPrimes (-1) 0 1) (x2 - 1))
  rw [sqClass_eq (iff_of_true a1 a2) hA, sqClass_eq hσ hB,
    sqClass_eq (s1.trans (hσ.trans s2.symm)) hC]

/-! ## The index of `2E(ℚ)` -/

/-- A point with `y = 0` is killed by `2`. -/
lemma two_nsmul_eq_zero_of_pointY_eq_zero {P : (ratCurve (-1) 0 1).toAffine.Point}
    (h : pointY P = 0) : 2 • P = 0 := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact nsmul_zero 2
  · change y = 0 at h
    rw [two_nsmul]
    refine Point.add_self_of_Y_eq ?_
    rw [twoTorsionCurve_negY, h, _root_.neg_zero]

/-- The curve, written with its coefficients. -/
lemma ratCurve_one_eq :
    ratCurve (-1) 0 1 = (⟨0, 0, 0, -((1 : ℕ) : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ) := by
  simp only [ratCurve, twoTorsionCurve]
  norm_num

lemma two_nsmul_eq_zero_of_isOfFinAddOrder :
    ∀ P : (ratCurve (-1) 0 1).toAffine.Point, IsOfFinAddOrder P → 2 • P = 0 := by
  rw [ratCurve_one_eq]
  exact fun P hP => (CMPoints.isOfFinAddOrder_iff_two_nsmul_eq_zero (d := 1) (by norm_num) P).1 hP

/-- A point of finite order is the point at infinity or has `y = 0`. -/
lemma pointY_eq_zero_of_isOfFinAddOrder :
    ∀ P : (ratCurve (-1) 0 1).toAffine.Point, IsOfFinAddOrder P → pointY P = 0 := by
  rw [ratCurve_one_eq]
  rintro (_ | ⟨x, y, h⟩) hfin
  · rfl
  · by_contra hy
    exact CMPoints.not_isOfFinAddOrder_of_ne_zero (d := 1) (by norm_num) h hy hfin

instance finite_quotient : Finite ((ratCurve (-1) 0 1).toAffine.Point ⧸
    (nsmulAddMonoidHom (α := (ratCurve (-1) 0 1).toAffine.Point) 2).range) := by
  haveI := finiteIndex_two_nsmul (e₁ := -1) (e₂ := 0) (e₃ := 1) (by norm_num) (by norm_num)
    (by norm_num)
  exact AddSubgroup.finite_quotient_of_finiteIndex

/-- **If there is a point of infinite order, `E(ℚ) / 2E(ℚ)` has at most 4 elements.** -/
theorem card_quotient_one_le (P₀ : (ratCurve (-1) 0 1).toAffine.Point)
    (hP₀ : ¬ IsOfFinAddOrder P₀) :
    Nat.card ((ratCurve (-1) 0 1).toAffine.Point ⧸
      (nsmulAddMonoidHom (α := (ratCurve (-1) 0 1).toAffine.Point) 2).range) ≤ 4 := by
  classical
  set H := (nsmulAddMonoidHom (α := (ratCurve (-1) 0 1).toAffine.Point) 2).range with hH
  let B := {P : (ratCurve (-1) 0 1).toAffine.Point // pointY P ≠ 0}
  let g : B → (ratCurve (-1) 0 1).toAffine.Point ⧸ H := fun P => (P.1 : _ ⧸ H)
  let f : B → Bool × ZMod 2 := fun P => codeOne P.1
  have hfac : g.FactorsThrough f := by
    intro P Q hPQ
    exact QuotientAddGroup.eq_iff_sub_mem.2
      (sub_mem_range_of_descentClass_eq (by norm_num) (by norm_num) (by norm_num) P.2 Q.2
        (descentClass_eq_of_codeOne_eq P.2 Q.2 hPQ))
  have hsurj : Function.Surjective (Function.extend f g fun _ => 0) := by
    intro q
    obtain ⟨Q, rfl⟩ := QuotientAddGroup.mk_surjective q
    by_cases hQ : pointY Q = 0
    · have h2Q := two_nsmul_eq_zero_of_pointY_eq_zero hQ
      have hR : pointY (Q + 2 • P₀) ≠ 0 := by
        intro h0
        have h2R := two_nsmul_eq_zero_of_pointY_eq_zero h0
        rw [nsmul_add, h2Q, zero_add, ← mul_nsmul] at h2R
        exact hP₀ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2 * 2, by norm_num, h2R⟩)
      refine ⟨f ⟨Q + 2 • P₀, hR⟩, ?_⟩
      rw [hfac.extend_apply _ ⟨Q + 2 • P₀, hR⟩]
      refine QuotientAddGroup.eq_iff_sub_mem.2 ?_
      rw [add_sub_cancel_left]
      exact ⟨P₀, rfl⟩
    · exact ⟨f ⟨Q, hQ⟩, hfac.extend_apply _ ⟨Q, hQ⟩⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  have hcode : Nat.card (Bool × ZMod 2) = 4 := by
    simp [Nat.card_eq_fintype_card]
  omega

/-! ## A lower bound for the index of `2G` -/

/-- In a finitely generated abelian group whose torsion is killed by `2`, with four
distinct elements killed by `2` and an element of infinite order, `G / 2G` has at
least 8 elements. -/
theorem eight_le_card_quotient {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (htors : ∀ g : G, IsOfFinAddOrder g → 2 • g = 0)
    (t : Fin 4 → G) (ht : Function.Injective t) (ht2 : ∀ i, 2 • t i = 0)
    [Finite (G ⧸ (nsmulAddMonoidHom (α := G) 2).range)]
    (P₀ : G) (hP₀ : ¬ IsOfFinAddOrder P₀) :
    8 ≤ Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) := by
  classical
  haveI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 inferInstance
  set Tor : Submodule ℤ G := Submodule.torsion ℤ G with hTor
  have hmem : ∀ g : G, g ∈ Tor ↔ IsOfFinAddOrder g := by
    intro g
    rw [hTor, Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨a, ha⟩
      have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨(a : ℤ).natAbs, Int.natAbs_pos.2 ha0, ?_⟩
      have h1 : ((a : ℤ).natAbs : ℤ) • g = 0 := by
        rcases Int.natAbs_eq (a : ℤ) with h | h
        · rw [← h]
          exact ha
        · have : ((a : ℤ).natAbs : ℤ) = -(a : ℤ) := by omega
          rw [this, neg_smul]
          exact neg_eq_zero.2 ha
      exact_mod_cast h1
    · intro hg
      obtain ⟨k, hk, hkg⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hg
      refine ⟨⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hk.ne')⟩, ?_⟩
      show (k : ℤ) • g = 0
      exact_mod_cast hkg
  set π : G →ₗ[ℤ] G ⧸ Tor := Tor.mkQ with hπ
  have hπ0 : ∀ g : G, π g = 0 ↔ IsOfFinAddOrder g := by
    intro g
    rw [hπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hmem]
  let b := Module.finBasis ℤ (G ⧸ Tor)
  set r := Module.finrank ℤ (G ⧸ Tor) with hr
  have hr1 : 1 ≤ r := by
    by_contra hlt
    have hr0 : Module.finrank ℤ (G ⧸ Tor) = 0 := by omega
    have hsub : Subsingleton (G ⧸ Tor) := Module.finrank_zero_iff.1 hr0
    exact hP₀ ((hπ0 P₀).1 (Subsingleton.elim _ _))
  have hH : ∀ g : G, g ∈ (nsmulAddMonoidHom (α := G) 2).range ↔ ∃ h : G, 2 • h = g := by
    intro g
    rfl
  let i0 : Fin r := ⟨0, by omega⟩
  obtain ⟨g0, hg0⟩ := Submodule.mkQ_surjective Tor (b i0)
  let F : Fin 4 × Fin 2 → G ⧸ (nsmulAddMonoidHom (α := G) 2).range := fun x =>
    QuotientAddGroup.mk (t x.1 + ((x.2 : ℕ) : ℤ) • g0)
  have hF : Function.Injective F := by
    rintro ⟨i, e0⟩ ⟨i', e0'⟩ hxy
    have hsub := QuotientAddGroup.eq_iff_sub_mem.1 hxy
    obtain ⟨h, hh⟩ := (hH _).1 hsub
    have hti : ∀ j, π (t j) = 0 := fun j =>
      (hπ0 _).2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, by norm_num, ht2 j⟩)
    dsimp only at hh
    have hg0' : π g0 = b i0 := hg0
    have hπeq : (((e0 : ℕ) : ℤ) - ((e0' : ℕ) : ℤ)) • b i0 = (2 : ℤ) • π h := by
      have h2h : (2 : ℤ) • h = 2 • h := by rw [two_zsmul, two_nsmul]
      have e1 : (2 : ℤ) • π h = π (2 • h) := by rw [← h2h, map_zsmul]
      rw [e1, hh]
      simp only [map_sub, map_add, map_zsmul, hti, hg0', zero_add, sub_smul]
    have hrepr := congrArg b.repr hπeq
    simp only [map_zsmul, b.repr_self] at hrepr
    have hc0 := DFunLike.congr_fun hrepr i0
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hc0
    have he0 : e0 = e0' := by
      have := e0.isLt
      have := e0'.isLt
      apply Fin.ext
      omega
    subst he0
    have hdiff : 2 • h = t i - t i' := by
      rw [hh]
      abel
    have h4 : 2 • (2 • h) = 0 := by
      rw [hdiff, nsmul_sub, ht2, ht2, sub_zero]
    have hfin : IsOfFinAddOrder h :=
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨4, by norm_num, by
        rw [show 4 = 2 * 2 by norm_num, mul_nsmul]
        exact h4⟩
    have h2 : 2 • h = 0 := htors h hfin
    have hteq : t i = t i' := by
      rw [h2] at hdiff
      exact (sub_eq_zero.1 hdiff.symm)
    rw [ht hteq]
  have hle := Nat.card_le_card_of_injective F hF
  have hdom : Nat.card (Fin 4 × Fin 2) = 8 := by
    simp [Nat.card_eq_fintype_card]
  omega

/-! ## The four points -/

lemma nonsingular_two_torsion {x : ℚ} (h : x = 0 ∨ x = 1 ∨ x = -1) :
    (ratCurve (-1) 0 1).toAffine.Nonsingular x 0 := by
  rw [Affine.nonsingular_iff, twoTorsionCurve_equation]
  simp only [ratCurve, twoTorsionCurve]
  rcases h with rfl | rfl | rfl <;> norm_num

/-- The four points killed by `2`. -/
noncomputable def twoTorsion : Fin 4 → (ratCurve (-1) 0 1).toAffine.Point :=
  ![0, Point.some 0 0 (nonsingular_two_torsion (Or.inl rfl)),
    Point.some 1 0 (nonsingular_two_torsion (Or.inr (Or.inl rfl))),
    Point.some (-1) 0 (nonsingular_two_torsion (Or.inr (Or.inr rfl)))]

lemma pointToOption_twoTorsion : pointToOption ∘ twoTorsion =
    ![none, some ((0 : ℚ), (0 : ℚ)), some (1, 0), some (-1, 0)] := by
  funext i
  fin_cases i <;> rfl

lemma twoTorsion_injective : Function.Injective twoTorsion := by
  have hinj : Function.Injective (pointToOption ∘ twoTorsion) := by
    rw [pointToOption_twoTorsion]
    decide
  exact Function.Injective.of_comp hinj

lemma two_nsmul_twoTorsion (i : Fin 4) : 2 • twoTorsion i = 0 := by
  refine two_nsmul_eq_zero_of_pointY_eq_zero ?_
  fin_cases i <;> rfl

/-- **Every rational point of `y² = (x + 1) x (x − 1)` has finite order.** -/
theorem isOfFinAddOrder_one (P : (ratCurve (-1) 0 1).toAffine.Point) : IsOfFinAddOrder P := by
  by_contra hP
  haveI : AddGroup.FG (ratCurve (-1) 0 1).toAffine.Point := fg_congruent_one
  have h1 := card_quotient_one_le P hP
  have h2 := eight_le_card_quotient two_nsmul_eq_zero_of_isOfFinAddOrder twoTorsion
    twoTorsion_injective two_nsmul_twoTorsion P hP
  omega

lemma twoTorsion_surjective : Function.Surjective twoTorsion := by
  intro P
  have hy := pointY_eq_zero_of_isOfFinAddOrder P (isOfFinAddOrder_one P)
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · change y = 0 at hy
    subst hy
    have hE := (twoTorsionCurve_equation ..).1 h.1
    have hx : x = 0 ∨ x = 1 ∨ x = -1 := by
      have h0 : (x - (-1)) * (x - 0) * (x - 1) = 0 := by
        rw [← hE]
        norm_num
      rcases mul_eq_zero.1 h0 with h1 | h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

theorem card_point_ratCurve_one : Nat.card (ratCurve (-1) 0 1).toAffine.Point = 4 := by
  rw [← Nat.card_congr (Equiv.ofBijective twoTorsion ⟨twoTorsion_injective, twoTorsion_surjective⟩)]
  simp

end One

/-- **`y² = x³ − x` has exactly four rational points**, counting the point at infinity. -/
theorem card_point_curve_one :
    Nat.card ((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).toAffine.Point) = 4 := by
  have h : ratCurve (-1) 0 1 = (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ) := by
    simp only [ratCurve, twoTorsionCurve]
    norm_num
  rw [← h]
  exact One.card_point_ratCurve_one

end BSD
