import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233172DiagonalStrip
import Batteries.Tactic.OpenPrivate
import HardinA229532Split.Raw

/-! The six-column diagonal strip recurrence with a split certificate.

The trureturing module `HardinA233172DiagonalStrip` (1161e97e) proves
`finite_certificate` with one kernel decision per target class and scanner
state; each decision for the state that has seen both colours ranges over all
729 boundaries and 729 rows. Here that state uses
`HardinA229532Split.Raw.raw_successors`, whose decisions each cover the rows
with three fixed leading colours. The state that has not seen colour two has
only two valid boundaries and keeps one decision per target class. The proofs
that consume the certificate (`v_eq_w`, `a_eq_w`, `shifted_count` and
`result`) are repeated with the split certificate. -/

open scoped BigOperators
open D5.S3.Combinatorics.TraceAvoidingArrays

namespace HardinA233172Split

open HardinA233172DiagonalStrip
open HardinA233175PairStrip (Seen good finish)
open HardinA233251TriangleStrip (widthV widthStep widthTotal)
open HardinA233254TriangleStrip (Row rowLegal sum_rows)
open HardinA233255PairTransfer (Boundary)
open HardinA233255ShapeSymmetry (full_row)
open HardinA233255LiteralBridge (rowFinish rowWeight)

open private labels compatible v counting_bridge valid_next initial_valid firstCount
  initial_counts w distribution distribution_step distribution_relation
  from D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233172DiagonalStrip

theorem half_0 : ∀ p, Valid (true, false) p →
    classCount (true, false) p 0 = transfer (boundaryClass (true, false) p) 0 := by
  simp only [Valid, eq_self, true_and, true_implies]
  simp only [class_fibres, sum_rows, mul_ite, mul_one, mul_zero]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  decide +kernel

theorem half_1 : ∀ p, Valid (true, false) p →
    classCount (true, false) p 1 = transfer (boundaryClass (true, false) p) 1 := by
  simp only [Valid, eq_self, true_and, true_implies]
  simp only [class_fibres, sum_rows, mul_ite, mul_one, mul_zero]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  decide +kernel

theorem half_2 : ∀ p, Valid (true, false) p →
    classCount (true, false) p 2 = transfer (boundaryClass (true, false) p) 2 := by
  simp only [Valid, eq_self, true_and, true_implies]
  simp only [class_fibres, sum_rows, mul_ite, mul_one, mul_zero]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  decide +kernel

theorem half_3 : ∀ p, Valid (true, false) p →
    classCount (true, false) p 3 = transfer (boundaryClass (true, false) p) 3 := by
  simp only [Valid, eq_self, true_and, true_implies]
  simp only [class_fibres, sum_rows, mul_ite, mul_one, mul_zero]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  decide +kernel

theorem half_4 : ∀ p, Valid (true, false) p →
    classCount (true, false) p 4 = transfer (boundaryClass (true, false) p) 4 := by
  simp only [Valid, eq_self, true_and, true_implies]
  simp only [class_fibres, sum_rows, mul_ite, mul_one, mul_zero]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  decide +kernel

theorem half_5 : ∀ p, Valid (true, false) p →
    classCount (true, false) p 5 = transfer (boundaryClass (true, false) p) 5 := by
  simp only [Valid, eq_self, true_and, true_implies]
  simp only [class_fibres, sum_rows, mul_ite, mul_one, mul_zero]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  decide +kernel

theorem half_6 : ∀ p, Valid (true, false) p →
    classCount (true, false) p 6 = transfer (boundaryClass (true, false) p) 6 := by
  simp only [Valid, eq_self, true_and, true_implies]
  simp only [class_fibres, sum_rows, mul_ite, mul_one, mul_zero]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  decide +kernel

theorem half_7 : ∀ p, Valid (true, false) p →
    classCount (true, false) p 7 = transfer (boundaryClass (true, false) p) 7 := by
  simp only [Valid, eq_self, true_and, true_implies]
  simp only [class_fibres, sum_rows, mul_ite, mul_one, mul_zero]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  decide +kernel

theorem half_8 : ∀ p, Valid (true, false) p →
    classCount (true, false) p 8 = transfer (boundaryClass (true, false) p) 8 := by
  simp only [Valid, eq_self, true_and, true_implies]
  simp only [class_fibres, sum_rows, mul_ite, mul_one, mul_zero]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  decide +kernel

theorem half_9 : ∀ p, Valid (true, false) p →
    classCount (true, false) p 9 = transfer (boundaryClass (true, false) p) 9 := by
  simp only [Valid, eq_self, true_and, true_implies]
  simp only [class_fibres, sum_rows, mul_ite, mul_one, mul_zero]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  decide +kernel

theorem half_10 : ∀ p, Valid (true, false) p →
    classCount (true, false) p 10 = transfer (boundaryClass (true, false) p) 10 := by
  simp only [Valid, eq_self, true_and, true_implies]
  simp only [class_fibres, sum_rows, mul_ite, mul_one, mul_zero]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  decide +kernel

/-- The state that has seen colour one but not colour two: two valid boundaries. -/
theorem half_certificate : ∀ k : Fin 11, ∀ p, Valid (true, false) p →
    classCount (true, false) p k = transfer (boundaryClass (true, false) p) k := by
  intro k
  fin_cases k
  · exact half_0
  · exact half_1
  · exact half_2
  · exact half_3
  · exact half_4
  · exact half_5
  · exact half_6
  · exact half_7
  · exact half_8
  · exact half_9
  · exact half_10

/-- The state that has seen both colours, from the proper-row counts. -/
theorem full_certificate (p : Boundary) (hp : Valid (true, true) p) (k : Fin 11) :
    classCount (true, true) p k = transfer (boundaryClass (true, true) p) k := by
  have h := class_fibres (true, true) p k
  have hs (r : Boundary) : rowWeight (true, true) r = 64 ∧
      rowFinish (true, true) r = (true, true) := by
    simpa using (full_row 6 r).symm
  simp_rw [(hs _).1, (hs _).2] at h
  rw [← Finset.mul_sum] at h
  exact h.trans (HardinA229532Split.Raw.raw_successors p hp.2.1 k)

/-- The statement of `HardinA233172DiagonalStrip.finite_certificate`. -/
theorem split_certificate : ∀ s p, Valid s p → ∀ k,
    classCount s p k = transfer (boundaryClass s p) k := by
  rintro ⟨u, t⟩ p hp k
  cases u
  · exact absurd hp.1 Bool.false_ne_true
  cases t
  · exact half_certificate k p hp
  · exact full_certificate p hp k

private theorem v_eq_w_split (n : ℕ) (s : Seen) (p : Boundary) (h : Valid s p) :
    v n s p = w n (boundaryClass s p) := by
  induction n generalizing s p with
  | zero => rfl
  | succ n ih =>
    rw [v, widthV, widthStep]
    have hs : ∀ c : Row, (if rowLegal c ∧ compatible p c ∧ good s c then
        v n (finish s c) (labels c) else 0) =
        ∑ k : Fin 11, (if rowLegal c ∧ compatible p c ∧ good s c ∧
          boundaryClass (finish s c) (labels c) = k then (1 : ℤ) else 0) * w n k := by
      intro c
      by_cases hc : rowLegal c ∧ compatible p c ∧ good s c
      · rw [ite_eq_left hc, ih _ _ (valid_next s p h c hc)]
        simp [hc]
      · simp only [← and_assoc] at hc ⊢
        simp [hc]
    simp_rw [hs]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    change (∑ k : Fin 11, classCount s p k * w n k) = _
    simp_rw [split_certificate s p h]
    rfl

private theorem a_eq_w_split (n : ℕ) :
    (a (n + 1) : ℤ) = ∑ k : Fin 11, ![16, 8, 16, 16, 16, 16, 8, 16, 8, 16, 0] k * w n k := by
  rw [counting_bridge, widthTotal]
  have hs : ∀ c : Row, (if c 0 = 0 ∧ rowLegal c ∧ good (false, false) c then
      v n (finish (false, false) c) (labels c) else 0) =
      ∑ k : Fin 11, (if c 0 = 0 ∧ rowLegal c ∧ good (false, false) c ∧
        boundaryClass (finish (false, false) c) (labels c) = k then (1 : ℤ) else 0) *
          w n k := by
    intro c
    by_cases hc : c 0 = 0 ∧ rowLegal c ∧ good (false, false) c
    · rw [ite_eq_left hc, v_eq_w_split n _ _ (initial_valid c hc)]
      simp [hc]
    · simp only [← and_assoc] at hc ⊢
      simp [hc]
  simp_rw [hs]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  change (∑ k : Fin 11, firstCount k * w n k) = _
  simp_rw [initial_counts]

private theorem shifted_count_split (r : Fin 11) (n : ℕ) :
    (a (n + r.val + 1) : ℤ) = ∑ k : Fin 11, distribution r k * w n k := by
  induction r using Fin.induction generalizing n with
  | zero => exact a_eq_w_split n
  | succ r ih =>
    rw [show n + r.succ.val + 1 = (n + 1) + r.castSucc.val + 1 by
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega, ih]
    simp only [w, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← distribution_step]

/-- The statement of `HardinA233172DiagonalStrip.result`: Hardin's recurrence at every
height at least eleven. -/
theorem result (n : ℕ) :
    (a (n + 11) : ℤ) = 1216 * a (n + 10) - 303104 * a (n + 9) - 6553600 * a (n + 8) + 6056574976 *
      a (n + 7) - 287762808832 * a (n + 6) - 18622978195456 * a (n + 5) + 1482141674242048 * a (n
      + 4) - 15199648742375424 * a (n + 3) - 522417556774977536 * a (n + 2) + 5764607523034234880
      * a (n + 1) := by
  have h0 := shifted_count_split (0 : Fin 11) n
  have h1 := shifted_count_split (1 : Fin 11) n
  have h2 := shifted_count_split (2 : Fin 11) n
  have h3 := shifted_count_split (3 : Fin 11) n
  have h4 := shifted_count_split (4 : Fin 11) n
  have h5 := shifted_count_split (5 : Fin 11) n
  have h6 := shifted_count_split (6 : Fin 11) n
  have h7 := shifted_count_split (7 : Fin 11) n
  have h8 := shifted_count_split (8 : Fin 11) n
  have h9 := shifted_count_split (9 : Fin 11) n
  have h10 := shifted_count_split (10 : Fin 11) n
  change (a (n + 1) : ℤ) = _ at h0
  change (a (n + 2) : ℤ) = _ at h1
  change (a (n + 3) : ℤ) = _ at h2
  change (a (n + 4) : ℤ) = _ at h3
  change (a (n + 5) : ℤ) = _ at h4
  change (a (n + 6) : ℤ) = _ at h5
  change (a (n + 7) : ℤ) = _ at h6
  change (a (n + 8) : ℤ) = _ at h7
  change (a (n + 9) : ℤ) = _ at h8
  change (a (n + 10) : ℤ) = _ at h9
  change (a (n + 11) : ℤ) = _ at h10
  rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  simp only [distribution_relation, sub_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]

end HardinA233172Split
