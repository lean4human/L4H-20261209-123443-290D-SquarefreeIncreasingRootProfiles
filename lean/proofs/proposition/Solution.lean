-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification
import D5.S3.Combinatorics.Permutation.IncreasingRoots.SquarefreeClassification

set_option autoImplicit false

open D5.S3.Combinatorics.Permutation.IncreasingRoots

private theorem wishpool_rootProfile_eq {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    SquarefreeIncreasingRootProfiles.RootProfile π = RootProfile π := by
  refine Set.ext fun k => ?_
  change ((k ∣ n ∧ 1 < k ∧ k < n) ∧ SquarefreeIncreasingRootProfiles.IncreasingRoot π k) ↔
    (1 < k ∧ k < n ∧ IncreasingRoot π k)
  have hf := ExactClassification.increasingRoot_iff_paper_fibers (k := k) hn π
  change IncreasingRoot π k ↔ (0 < k ∧ k ∣ n ∧
    ∃ part : Fin n → Fin k,
      (∀ i j : Fin n, i < j → part i = part j → π i < π j) ∧
      ∀ c : Fin k, (Finset.univ.filter fun i : Fin n => part i = c).card = n / k) at hf
  constructor
  · rintro ⟨⟨hdiv, hk, hkn⟩, part, hsize, hinc⟩
    exact ⟨hk, hkn, hf.mpr ⟨Nat.zero_lt_one.trans hk, hdiv, part, hinc, hsize⟩⟩
  · rintro ⟨hk, hkn, hroot⟩
    obtain ⟨_, hdiv, part, hinc, hsize⟩ := hf.mp hroot
    exact ⟨⟨hdiv, hk, hkn⟩, part, hsize, hinc⟩

private theorem wishpool_upset_iff (n : ℕ) (U : Set ℕ) :
    SquarefreeIncreasingRootProfiles.ProperDivisorUpset n U ↔
      ExactClassification.ProperDivisorUpset n U := by
  constructor
  · intro h
    constructor
    · intro k hk
      have hproper := h.1 k hk
      exact ⟨hproper.2.1, hproper.2.2, hproper.1⟩
    · intro k l hk hl hkl
      exact h.2 k hk l ⟨hl.2.2, hl.1, hl.2.1⟩ hkl
  · intro h
    constructor
    · intro k hk
      have hproper := h.1 hk
      exact ⟨hproper.2.2, hproper.1, hproper.2.1⟩
    · intro k hk l hl hkl
      exact h.2 (a := k) (b := l) hk ⟨hl.2.1, hl.2.2, hl.1⟩ hkl

private theorem wishpool_allProfiles_iff {n : ℕ} (hn : 0 < n) :
    SquarefreeIncreasingRootProfiles.AllProfiles n ↔ SquarefreeClassification.AllProfiles n := by
  constructor
  · intro h U hU
    obtain ⟨π, hπ⟩ := h U ((wishpool_upset_iff n U).mpr hU)
    exact ⟨π, (wishpool_rootProfile_eq hn π).symm.trans hπ⟩
  · intro h U hU
    obtain ⟨π, hπ⟩ := h U ((wishpool_upset_iff n U).mp hU)
    exact ⟨π, (wishpool_rootProfile_eq hn π).trans hπ⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn hsq
  have hprofiles := wishpool_allProfiles_iff hn
  have hclassification := SquarefreeClassification.all_profiles_squarefree_iff hsq
  constructor
  · intro h
    rcases hclassification.mp (hprofiles.mp h) with
      hsmall | ⟨p, q, r, hp, hq, hr, hpq, hqr, hprod, hspan⟩
    · exact Or.inl hsmall
    · refine Or.inr ⟨p, q, r, hp, hq, hr, hpq, hqr, hprod.symm, ?_⟩
      rintro ⟨a, b, hsum⟩
      exact hspan ⟨a, b, hsum.symm⟩
  · intro h
    apply hprofiles.mpr
    apply hclassification.mpr
    rcases h with hsmall | ⟨p, q, r, hp, hq, hr, hpq, hqr, hprod, hspan⟩
    · exact Or.inl hsmall
    · refine Or.inr ⟨p, q, r, hp, hq, hr, hpq, hqr, hprod.symm, ?_⟩
      rintro ⟨a, b, hsum⟩
      exact hspan ⟨a, b, hsum.symm⟩
