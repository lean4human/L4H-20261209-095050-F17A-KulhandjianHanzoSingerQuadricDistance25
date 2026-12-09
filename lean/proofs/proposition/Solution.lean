-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Quantum.Information.SingerQuadricQuditDistanceBound

open D5.S3.Quantum.Information.SingerQuadricQuditDistanceBound in
theorem wishpool_solution : wishpool_target_prop := by
  intro p hp hodd α hα
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hvCentral, hvNonstabilizer, hvWeight⟩ := result p hp hodd α hα
  have hH : SingerDistance25.tauH α = tauH α := by
    funext i
    by_cases h : Algebra.trace (ZMod p) (GaloisField p 3) (α ^ i.val) = 0 <;>
      simp [SingerDistance25.tauH, tauH, h]
  have hQ : SingerDistance25.tauQ α = tauQ α := by
    funext i
    by_cases h : Algebra.trace (ZMod p) (GaloisField p 3) (α ^ (2 * i.val)) = 0 <;>
      simp [SingerDistance25.tauQ, tauQ, h]
  have hStabilizers : SingerDistance25.stabilizers α = stabilizers α := by
    simp only [SingerDistance25.stabilizers, stabilizers, SingerDistance25.B, B,
      SingerDistance25.A, A, SingerDistance25.MQ, MQ, hH, hQ]
  have hCentralizer : SingerDistance25.centralizer α = centralizer α := by
    simp only [SingerDistance25.centralizer, centralizer, hStabilizers, SingerDistance25.symp, symp]
  have hWeight : SingerDistance25.wt v = wt v := by
    unfold SingerDistance25.wt wt
    apply congrArg Finset.card
    ext i <;> simp only [Finset.mem_filter]
  refine ⟨v, ?_, ?_, ?_⟩
  · simpa only [hCentralizer] using hvCentral
  · simpa only [hStabilizers] using hvNonstabilizer
  · simpa only [hWeight] using hvWeight
