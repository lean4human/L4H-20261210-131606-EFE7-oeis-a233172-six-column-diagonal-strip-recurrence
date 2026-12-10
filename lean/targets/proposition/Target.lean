import Mathlib

/-- Earlier in row-major order means a smaller row, or the same row and a smaller column. -/
def hardinA233172Prior {n : ℕ} (A : Fin n × Fin 6 → Fin 6)
    (i : Fin n) (j : Fin 6) (colour : Fin 6) : Prop :=
  ∃ r k, (r < i ∨ r = i ∧ k < j) ∧ A (r, k) = colour

/-- The top-left, horizontal, diagonal, and first-occurrence rules of A233172. -/
def hardinA233172Legal {n : ℕ} (A : Fin n × Fin 6 → Fin 6) : Prop :=
  (∃ i : Fin n, i.val = 0 ∧ A (i, 0) = 0) ∧
  (∀ (i : Fin n) (j : Fin 5),
    A (i, j.castSucc) ≠ A (i, j.succ) ∧
      (A (i, j.castSucc)).val + (A (i, j.succ)).val ≠ 5) ∧
  (∀ (i : Fin n) (h : i.val + 1 < n) (j : Fin 5),
    (A (i, j.castSucc) ≠ A (⟨i.val + 1, h⟩, j.succ) ∧
      (A (i, j.castSucc)).val + (A (⟨i.val + 1, h⟩, j.succ)).val ≠ 5) ∧
    (A (i, j.succ) ≠ A (⟨i.val + 1, h⟩, j.castSucc) ∧
      (A (i, j.succ)).val + (A (⟨i.val + 1, h⟩, j.castSucc)).val ≠ 5)) ∧
  (∀ (i : Fin n) (j : Fin 6),
    ((A (i, j) = 2 ∨ A (i, j) = 3 ∨ A (i, j) = 4) → hardinA233172Prior A i j 1) ∧
    (A (i, j) = 3 → hardinA233172Prior A i j 2))

noncomputable def hardinA233172Count (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun A : Fin n × Fin 6 → Fin 6 => hardinA233172Legal A)).card

/-- Indexing by n + 11 starts with the first ten positive-height counts. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (hardinA233172Count (n + 11) : ℤ) =
      1216 * hardinA233172Count (n + 10) - 303104 * hardinA233172Count (n + 9) -
      6553600 * hardinA233172Count (n + 8) + 6056574976 * hardinA233172Count (n + 7) -
      287762808832 * hardinA233172Count (n + 6) - 18622978195456 * hardinA233172Count (n + 5) +
      1482141674242048 * hardinA233172Count (n + 4) - 15199648742375424 * hardinA233172Count (n + 3) -
      522417556774977536 * hardinA233172Count (n + 2) + 5764607523034234880 * hardinA233172Count (n + 1)
