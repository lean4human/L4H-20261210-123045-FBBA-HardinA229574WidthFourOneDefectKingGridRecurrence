import Mathlib

/-- A bond between neighbouring cells of a free rectangular king grid. -/
inductive HardinA229574Edge (n k : ℕ)
  | horizontal (i : Fin n) (j : Fin (k - 1))
  | vertical (i : Fin (n - 1)) (j : Fin k)
  | diagonal (i : Fin (n - 1)) (j : Fin (k - 1))
  | antidiagonal (i : Fin (n - 1)) (j : Fin (k - 1))

def hardinA229574Lo {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

def hardinA229574Hi {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

def hardinA229574FirstCell {n k : ℕ} : HardinA229574Edge n k → Fin n × Fin k
  | .horizontal i j => (i, hardinA229574Lo j)
  | .vertical i j => (hardinA229574Lo i, j)
  | .diagonal i j => (hardinA229574Lo i, hardinA229574Lo j)
  | .antidiagonal i j => (hardinA229574Lo i, hardinA229574Hi j)

def hardinA229574SecondCell {n k : ℕ} : HardinA229574Edge n k → Fin n × Fin k
  | .horizontal i j => (i, hardinA229574Hi j)
  | .vertical i j => (hardinA229574Hi i, j)
  | .diagonal i j => (hardinA229574Hi i, hardinA229574Hi j)
  | .antidiagonal i j => (hardinA229574Hi i, hardinA229574Lo j)

def hardinA229574Mono {n k : ℕ} (f : Fin n × Fin k → Fin 4)
    (e : HardinA229574Edge n k) : Prop :=
  f (hardinA229574FirstCell e) = f (hardinA229574SecondCell e)

def hardinA229574OneDefect {n k : ℕ} (f : Fin n × Fin k → Fin 4) : Prop :=
  ∃! e, hardinA229574Mono f e

/-- Each smaller colour occurs earlier in the row-major word. -/
def hardinA229574RowMajor {n k : ℕ} (f : Fin n × Fin k → Fin 4) : Prop :=
  let word : Fin (n * k) → Fin 4 := fun i => f (finProdFinEquiv.symm i)
  ∀ i b, b < word i → ∃ j, j < i ∧ word j = b

noncomputable def hardinA229574Count (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun f : Fin n × Fin k → Fin 4 =>
      hardinA229574OneDefect f ∧ hardinA229574RowMajor f)).card

/-- OEIS A229574, FORMULA, the empirical recurrence at width four. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 7 < n →
    (hardinA229574Count n 4 : ℤ) =
      6 * (hardinA229574Count (n - 1) 4 : ℤ) -
        13 * (hardinA229574Count (n - 2) 4 : ℤ) +
        12 * (hardinA229574Count (n - 3) 4 : ℤ) -
        4 * (hardinA229574Count (n - 4) 4 : ℤ)
