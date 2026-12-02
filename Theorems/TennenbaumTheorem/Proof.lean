import Theorems.TennenbaumTheorem.Equiv
import Theorems.TennenbaumTheorem.Final

/-!
# Tennenbaum's theorem: proof

Statement B (`B.Statement`) is proved in `Final.lean` (`B_main`), by the argument of Kaye (1991),
Ch. 11: representability of primitive recursive functions in PA models (`Repr.lean`), overspill
(`Num.lean`), a coding of the first-halting-stage sets inside a nonstandard model (`Tenn.lean`),
recursive inseparability (`Insep.lean`) and computability of the decoded set (`Final.lean`).
By the locked equivalence `equiv`, this gives `A.Statement`.
-/

namespace TuriMath.TennenbaumTheorem

/-- **Tennenbaum's theorem.** No countable nonstandard model of PA is recursive. -/
theorem main : A.Statement := equiv.2 Final.B_main

end TuriMath.TennenbaumTheorem
