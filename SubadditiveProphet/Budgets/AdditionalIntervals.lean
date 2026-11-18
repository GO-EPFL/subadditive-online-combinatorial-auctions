import SubadditiveProphet.Budgets.ManyRecords

namespace SubadditiveProphet.Budgets
open Interval Box

def zI : Box :=
  (((pt 2).mul (rI.pow 3)).mul cI).sub (((rI.pow 4).mul ((pt 1).sub (rI.pow 2))).mul (pt (1/2)))

theorem z_in : zI.Contains Z := by
  simpa [zI,Z,div_eq_mul_inv] using
    (((contains_pt 2).mul (r_in.pow 3)).mul c_in).sub
      (((r_in.pow 4).mul ((contains_pt 1).sub (r_in.pow 2))).mul (contains_pt (1/2)))

end SubadditiveProphet.Budgets
