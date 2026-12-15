-- trureturing-ref: ffbcb35c82eade67dcebc4d8d413702e6787807f
import Target
import D5.S3.Combinatorics.Permutation.IncreasingRoots.SquarefreeClassification

open D5.S3.Combinatorics.Permutation.IncreasingRoots

lemma rootsSame {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    SquarefreeIncreasingRootProfiles.RootProfile π = RootProfile π := by
  ext k
  change (_ ∧ _) ↔ (1 < k ∧ k < n ∧ IncreasingRoot π k)
  rw [ExactClassification.increasingRoot_iff_paper_fibers hn π]
  constructor
  · rintro ⟨⟨d,a,b⟩,f,s,t⟩
    exact ⟨a,b,by omega,d,f,fun {_ _} h eq => t _ _ h eq,s⟩
  · rintro ⟨a,b,_,d,f,t,s⟩
    exact ⟨⟨d,a,b⟩,f,s,fun _ _ h eq => t h eq⟩

lemma upSame (n : ℕ) (U : Set ℕ) :
    SquarefreeIncreasingRootProfiles.ProperDivisorUpset n U ↔
      ExactClassification.ProperDivisorUpset n U := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun {k} hk => ?_,fun {k l} hk hl d => b k hk l ⟨hl.2.2,hl.1,hl.2.1⟩ d⟩
    obtain ⟨d,x,y⟩ := a k hk
    exact ⟨x,y,d⟩
  · rintro ⟨a,b⟩
    refine ⟨fun k hk => ?_,fun k hk l hl d => b hk ⟨hl.2.1,hl.2.2,hl.1⟩ d⟩
    obtain ⟨x,y,d⟩ := a hk
    exact ⟨d,x,y⟩

lemma allSame {n : ℕ} (hn : 0 < n) :
    SquarefreeIncreasingRootProfiles.AllProfiles n ↔ SquarefreeClassification.AllProfiles n := by
  unfold SquarefreeIncreasingRootProfiles.AllProfiles SquarefreeClassification.AllProfiles
  simp only [upSame,rootsSame hn]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn sq
  rw [allSame hn, SquarefreeClassification.all_profiles_squarefree_iff sq]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨p,q,r,hp,hq,hr,a,b,e,no⟩
    refine ⟨p,q,r,hp,hq,hr,a,b,e.symm,?_⟩
    rintro ⟨x,y,h⟩
    exact no ⟨x,y,h.symm⟩
  · rintro ⟨p,q,r,hp,hq,hr,a,b,e,no⟩
    refine ⟨p,q,r,hp,hq,hr,a,b,e.symm,?_⟩
    rintro ⟨x,y,h⟩
    exact no ⟨x,y,h.symm⟩
