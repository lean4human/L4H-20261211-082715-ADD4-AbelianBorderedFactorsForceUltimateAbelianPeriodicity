import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (w : ℕ → Fin k),
    let letterCount (start length : ℕ) (a : Fin k) : ℕ :=
      ((Finset.range length).filter (fun offset => w (start + offset) = a)).card
    (∃ C : ℕ, ∀ (start length : ℕ), C ≤ length →
      ∃ borderLength : ℕ, 0 < borderLength ∧ borderLength < length ∧
        ∀ a : Fin k, letterCount start borderLength a =
          letterCount (start + (length - borderLength)) borderLength a) →
    ∃ prefixLength period : ℕ, 0 < period ∧
      ∀ (i j : ℕ) (a : Fin k),
        letterCount (prefixLength + i * period) period a =
          letterCount (prefixLength + j * period) period a
