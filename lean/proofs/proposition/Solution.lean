-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233172DiagonalStrip
import HardinA233172Split

open D5.S3.Combinatorics.TraceAvoidingArrays

private theorem hardinA233172Legal_iff {n : ℕ} (A : Fin n × Fin 6 → Fin 6) :
    hardinA233172Legal A ↔
      HardinA233251TriangleStrip.widthLegal HardinA233254TriangleStrip.rowLegal
        HardinA233172DiagonalStrip.bonds A := by
  -- With neither colour seen initially, both precedence rules use a strict row-major predecessor.
  simp only [hardinA233172Legal, hardinA233172Prior,
    HardinA233251TriangleStrip.widthLegal, HardinA233254TriangleStrip.rowLegal,
    HardinA233172DiagonalStrip.bonds, HardinA233251TriangleStrip.widthNormal,
    Bool.false_eq_true, false_or] <;> rfl'

private theorem hardinA233172Count_eq (n : ℕ) :
    hardinA233172Count n = HardinA233172DiagonalStrip.a n := by
  unfold hardinA233172Count HardinA233172DiagonalStrip.a
  apply congrArg Finset.card
  apply Finset.ext
  intro A
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hardinA233172Legal_iff A

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simpa only [hardinA233172Count_eq] using HardinA233172Split.result n
