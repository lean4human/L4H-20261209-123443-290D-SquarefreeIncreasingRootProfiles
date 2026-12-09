import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.Perm.Basic

/-- The nontrivial proper divisors used as numbers of subsequences. -/
def SquarefreeIncreasingRootProfiles.ProperDivisor (n k : ℕ) : Prop :=
  k ∣ n ∧ 1 < k ∧ k < n

/-- Label the positions by their subsequence, with equal-size, increasing fibers. -/
def SquarefreeIncreasingRootProfiles.IncreasingRoot {n : ℕ}
    (π : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ part : Fin n → Fin k,
    (∀ c : Fin k, (Finset.univ.filter fun i : Fin n => part i = c).card = n / k) ∧
    (∀ i j : Fin n, i < j → part i = part j → π i < π j)

def SquarefreeIncreasingRootProfiles.RootProfile {n : ℕ}
    (π : Equiv.Perm (Fin n)) : Set ℕ :=
  {k | ProperDivisor n k ∧ IncreasingRoot π k}

def SquarefreeIncreasingRootProfiles.ProperDivisorUpset (n : ℕ) (U : Set ℕ) : Prop :=
  (∀ k ∈ U, ProperDivisor n k) ∧
  (∀ k ∈ U, ∀ l : ℕ, ProperDivisor n l → k ∣ l → l ∈ U)

def SquarefreeIncreasingRootProfiles.AllProfiles (n : ℕ) : Prop :=
  ∀ U : Set ℕ, ProperDivisorUpset n U → ∃ π : Equiv.Perm (Fin n), RootProfile π = U

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n → Squarefree n →
    (SquarefreeIncreasingRootProfiles.AllProfiles n ↔
      n.primeFactors.card ≤ 2 ∨
        ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ n = p * q * r ∧
          ¬ ∃ a b : ℕ, r = a * p + b * q)
