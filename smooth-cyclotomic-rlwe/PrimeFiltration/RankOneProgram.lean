import PrimeFiltration.RankOneArithmetic
import QL.Algo.Lattice.LLL

namespace PrimeFiltration.RankOne
open QL QL.P01

/-- The first row of binary LLL on the inverse ordinary trace Gram matrix. -/
noncomputable def first (G : MatQ) : Fin 2 → ℤ := lllRat (inv2 G) 0

/-- Return the two written coefficients of the field-valued form and its rational scale. -/
noncomputable def initializeLine (p : ℕ) (x : WrittenLattice 2 1) : PairQ × ℚ :=
  let h := x.2 0 0
  let C := idealRows x
  finish p h C (first (gram p h C))

end PrimeFiltration.RankOne
