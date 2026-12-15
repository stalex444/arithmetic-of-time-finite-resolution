module
public import CoincidenceCount.Rows.RowQEncl
public import CoincidenceCount.Rows.RowQData
-- The remaining imports are for BUILD ORDER ONLY (so that this heavy module is compiled alone, after
-- the other rows); nothing of them is used here.
public import CoincidenceCount.Assembly
public import CoincidenceCount.Rows.Unique

@[expose] public section
/-!
# CoincidenceCount.Rows.RowQCheck

THE KERNEL CHECK for f = X⁴ − X − 1: the whole certificate through the general tree checker
(`rowOKPT`, CoincidenceCount/Gen/Tree.lean), ONE kernel evaluation, on the data of CoincidenceCount/Rows/RowQData.lean and the
pair test `P` of CoincidenceCount/Rows/RowQEncl.lean.  It checks: the enclosure of the positive real root (sign change
and interval arithmetic); that no trap state is 0 and every successor of a trap state is in the trap or
is killed by the real test or the pair test; that every successor of a live state is live, in the trap,
or killed; the weight inequality `q·(2u(s₀) + u(s₁) + u(s₋₁)) ≤ p·u(s)` at every live state, with
`p/q` the μ of the author's certificate; that 0 is live with positive weight; and the Taylor test at `4q/p`.
This file is heavy (the kernel evaluates about 18,000 successor tests); nothing else is in it.
-/

namespace CoincidenceCount.RowQ

theorem row_ok : rowOKPT c [tR] P trap live p q = true := by decide +kernel

/-- Control: the trees hold the stated numbers of states. -/
theorem sizes : live.size = 1253 ∧ trap.size = 4868 := by decide +kernel

end CoincidenceCount.RowQ
