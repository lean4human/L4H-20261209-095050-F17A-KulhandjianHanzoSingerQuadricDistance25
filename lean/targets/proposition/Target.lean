import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
The definitions follow the trace construction in arXiv:2610.02392v1.
Adapted from TrureTuring's SingerQuadricQuditDistanceBound (Apache-2.0),
revision 837f9c718ae0607cf45876459311ba4677717d22.
-/

abbrev SingerDistance25.Index (p : ℕ) := Fin (p ^ 2 + p + 1)
abbrev SingerDistance25.Pauli (p : ℕ) :=
  (SingerDistance25.Index p → ZMod p) × (SingerDistance25.Index p → ZMod p)

noncomputable def SingerDistance25.tauH {p : ℕ} [Fact p.Prime]
    (α : GaloisField p 3) : SingerDistance25.Index p → ZMod p := by
  classical
  exact fun i => if Algebra.trace (ZMod p) (GaloisField p 3) (α ^ i.val) = 0 then 1 else 0

noncomputable def SingerDistance25.tauQ {p : ℕ} [Fact p.Prime]
    (α : GaloisField p 3) : SingerDistance25.Index p → ZMod p := by
  classical
  exact fun i => if Algebra.trace (ZMod p) (GaloisField p 3) (α ^ (2 * i.val)) = 0 then 1 else 0

open SingerDistance25 in
noncomputable def SingerDistance25.A {p : ℕ} [Fact p.Prime] (α : GaloisField p 3) :
    Matrix (Index p) (Index p) (ZMod p) :=
  Matrix.circulant (tauH α)

open SingerDistance25 in
noncomputable def SingerDistance25.MQ {p : ℕ} [Fact p.Prime] (α : GaloisField p 3) :
    Matrix (Index p) (Index p) (ZMod p) :=
  Matrix.circulant (tauQ α)

open SingerDistance25 in
noncomputable def SingerDistance25.B {p : ℕ} [Fact p.Prime] (α : GaloisField p 3) :
    Matrix (Index p) (Index p) (ZMod p) :=
  MQ α * A α

open SingerDistance25 in
/-- Row combinations of the check matrix `(A | B)`. -/
def SingerDistance25.stabilizers {p : ℕ} [Fact p.Prime] (α : GaloisField p 3) : Set (Pauli p) :=
  {v | ∃ c : Index p → ZMod p, v = (Matrix.vecMul c (A α), Matrix.vecMul c (B α))}

open SingerDistance25 in
def SingerDistance25.symp {p : ℕ} (v w : Pauli p) : ZMod p :=
  dotProduct v.1 w.2 - dotProduct v.2 w.1

open SingerDistance25 in
def SingerDistance25.centralizer {p : ℕ} [Fact p.Prime] (α : GaloisField p 3) : Set (Pauli p) :=
  {v | ∀ w ∈ stabilizers α, symp v w = 0}

open SingerDistance25 in
noncomputable def SingerDistance25.wt {p : ℕ} (v : Pauli p) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => v.1 i ≠ 0 ∨ v.2 i ≠ 0).card

/-- Kulhandjian and Hanzo, arXiv:2610.02392v1, § VII, Conjecture 25. -/
def wishpool_target_prop : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), 2 < p →
    ∀ α : @GaloisField p ⟨hp⟩ 3, orderOf α = p ^ 3 - 1 →
      ∃ v : SingerDistance25.Pauli p,
        v ∈ @SingerDistance25.centralizer p ⟨hp⟩ α ∧
        v ∉ @SingerDistance25.stabilizers p ⟨hp⟩ α ∧
        SingerDistance25.wt v ≤ p + 1
