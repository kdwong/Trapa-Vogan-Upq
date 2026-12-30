import Upq.Statement

namespace Upq

/-- The standard algebraic Harish–Chandra pair of U(p,n), with compact
group U(p) × U(n). Its complexification is GL(p) × GL(n), its complex
Lie algebra is gl(p+n), and the compact types are the dominant integral
weights. See External/PrincipalSeries.md. -/
axiom External.standardPair (p n : ℕ) : Nonempty (UnitaryPair p n)

end Upq
