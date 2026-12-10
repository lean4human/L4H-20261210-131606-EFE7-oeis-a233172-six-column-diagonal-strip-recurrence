-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233172DiagonalStrip

open D5.S3.Combinatorics.TraceAvoidingArrays

private theorem hardinA233172Count_eq (n : ℕ) :
    hardinA233172Count n = HardinA233172DiagonalStrip.a n := by
  unfold hardinA233172Count HardinA233172DiagonalStrip.a
  apply congrArg Finset.card
  ext A
  have hfalse : (false : Bool) ≠ true := by decide
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hardinA233172Legal,
    HardinA233251TriangleStrip.widthLegal, HardinA233254TriangleStrip.rowLegal,
    HardinA233172DiagonalStrip.bonds, HardinA233251TriangleStrip.widthNormal,
    hfalse, false_or] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simpa only [hardinA233172Count_eq] using HardinA233172DiagonalStrip.result n
