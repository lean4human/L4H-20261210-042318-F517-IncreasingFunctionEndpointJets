import Mathlib

open Set
open scoped ContDiff

def IncreasingFunctionJets.unitInterval : Set ℝ := Icc 0 1

noncomputable def IncreasingFunctionJets.jet (j : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  iteratedDerivWithin j f IncreasingFunctionJets.unitInterval

def IncreasingFunctionJets.W (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {b | ∃ f : ℝ → ℝ, ContDiffOn ℝ n f IncreasingFunctionJets.unitInterval ∧
    MonotoneOn (IncreasingFunctionJets.jet n f) IncreasingFunctionJets.unitInterval ∧
    (∃ x ∈ IncreasingFunctionJets.unitInterval, ∃ y ∈ IncreasingFunctionJets.unitInterval,
      IncreasingFunctionJets.jet n f x ≠ IncreasingFunctionJets.jet n f y) ∧
    ∀ j : Fin (n + 1),
      IncreasingFunctionJets.jet j.val f 0 = 0 ∧ IncreasingFunctionJets.jet j.val f 1 = b j}

open IncreasingFunctionJets (jet W)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, IsOpen (W n) ∧
    ∀ b ∈ W n, ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f IncreasingFunctionJets.unitInterval ∧
      (∀ j : Fin (n + 1), jet j.val f 0 = 0 ∧ jet j.val f 1 = b j) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < jet (n + 1) f x) ∧
      jet (n + 1) f 0 = 1 ∧ jet (n + 1) f 1 = 1 ∧
      (∀ j : ℕ, n + 1 < j → jet j f 0 = 0 ∧ jet j f 1 = 0)
