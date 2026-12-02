import Mathlib

/-!
# Rank one from a generator modulo 2-torsion

`WeakBSD.finrank_eq_one_of_generator`: an abelian group whose elements are all of the form
`m • P + T` with `P` of infinite order and `2 • T = 0` has `Module.finrank ℤ` equal to one.
-/

set_option autoImplicit false

namespace WeakBSD

/-- An element of infinite order is not killed by a nonzero integer. -/
lemma zsmul_eq_zero_of_not_isOfFinAddOrder {A : Type*} [AddGroup A] {x : A}
    (hx : ¬ IsOfFinAddOrder x) {n : ℤ} (hn : n • x = 0) : n = 0 := by
  by_contra hne
  exact hx (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n, hne, hn⟩)

/-- An abelian group in which every element is an integer multiple of a fixed element `P` of
infinite order plus an element killed by `2` has rank one over `ℤ`. -/
theorem finrank_eq_one_of_generator {G : Type*} [AddCommGroup G] (P : G)
    (hP : ¬ IsOfFinAddOrder P)
    (h : ∀ Q : G, ∃ m : ℤ, ∃ T : G, 2 • T = 0 ∧ Q = m • P + T) :
    Module.finrank ℤ G = 1 := by
  classical
  have hdep : ∀ Q₁ Q₂ : G, ∃ a b : ℤ,
      a • Q₁ + b • Q₂ = 0 ∧ (a ≠ 0 ∨ b ≠ 0) := by
    intro Q₁ Q₂
    obtain ⟨m₁, T₁, hT₁, hQ₁⟩ := h Q₁
    obtain ⟨m₂, T₂, hT₂, hQ₂⟩ := h Q₂
    have hT₁' : (2 : ℤ) • T₁ = 0 := by exact_mod_cast hT₁
    have hT₂' : (2 : ℤ) • T₂ = 0 := by exact_mod_cast hT₂
    have hrel : (2 * m₂) • Q₁ + (-(2 * m₁)) • Q₂ = 0 := by
      calc
        (2 * m₂) • Q₁ + (-(2 * m₁)) • Q₂
            = m₂ • ((2 : ℤ) • T₁) - m₁ • ((2 : ℤ) • T₂) := by
                rw [hQ₁, hQ₂]
                module
        _ = 0 := by rw [hT₁', hT₂']; simp
    by_cases hm₁ : m₁ = 0
    · by_cases hm₂ : m₂ = 0
      · subst m₁
        subst m₂
        refine ⟨2, 0, ?_, Or.inl (by norm_num)⟩
        rw [zero_smul, zero_add] at hQ₁
        simpa [hQ₁] using hT₁'
      · exact ⟨2 * m₂, -(2 * m₁), hrel,
          Or.inl (mul_ne_zero (by norm_num) hm₂)⟩
    · exact ⟨2 * m₂, -(2 * m₁), hrel,
        Or.inr (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hm₁))⟩
  have hsingle : LinearIndependent ℤ (fun x : ({P} : Set G) => (x : G)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    apply zsmul_eq_zero_of_not_isOfFinAddOrder hP
    have hsum : (∑ j : ({P} : Set G), g j • (j : G)) = g i • (i : G) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        have hji' : j = i := by
          apply Subtype.ext
          have hjP : (j : G) = P := Set.mem_singleton_iff.mp j.property
          have hiP : (i : G) = P := Set.mem_singleton_iff.mp i.property
          exact hjP.trans hiP.symm
        exact (hji hji').elim
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hgi : g i • (i : G) = 0 := hsum.symm.trans hg
    have hiP : (i : G) = P := Set.mem_singleton_iff.mp i.property
    simpa [hiP] using hgi
  have hlow : 1 ≤ Module.rank ℤ G := by
    have hle := hsingle.cardinal_le_rank
    simpa using hle
  have hupp : Module.rank ℤ G ≤ 1 := by
    have hfin : ∀ s : Finset G, LinearIndependent ℤ (fun i : s => (i : G)) → s.card ≤ 1 := by
      intro s hs
      rw [Finset.card_le_one]
      intro x hx y hy
      by_contra hxy
      obtain ⟨a, b, hab, hne⟩ := hdep x y
      rw [linearIndependent_iff] at hs
      have hxy' : (⟨x, hx⟩ : s) ≠ ⟨y, hy⟩ := fun e => hxy (congrArg Subtype.val e)
      have hl : Finsupp.linearCombination ℤ (fun i : s => (i : G))
          (Finsupp.single (⟨x, hx⟩ : s) a + Finsupp.single (⟨y, hy⟩ : s) b) = 0 := by
        rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
        exact hab
      have hl0 := hs _ hl
      have ha : a = 0 := by
        have h1 := congrArg (fun f : s →₀ ℤ => f ⟨x, hx⟩) hl0
        simpa [Finsupp.single_apply, hxy', Ne.symm hxy'] using h1
      have hb : b = 0 := by
        have h1 := congrArg (fun f : s →₀ ℤ => f ⟨y, hy⟩) hl0
        simpa [Finsupp.single_apply, hxy', Ne.symm hxy'] using h1
      rcases hne with ha0 | hb0
      · exact ha0 ha
      · exact hb0 hb
    exact_mod_cast rank_le (R := ℤ) (M := G) hfin
  have hrank : Module.rank ℤ G = 1 := le_antisymm hupp hlow
  simp [Module.finrank, hrank]

end WeakBSD
