# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Control for hole H6 (docs/plan/ULTRAPLAN.adoc): a correct function that must
# still verify.
#
# expect-exit: 0
# expect: Control.Popcount_pc_bv_kernighan_lemma  z3=unsat  cvc5=unsat
# expect: Control.Popcount_pc_vc_callpre_0  z3=unsat  cvc5=unsat
# expect: Control.Popcount_pc_vc_term_0  z3=unsat  cvc5=unsat
# expect: Exit=0

defmodule Control.Popcount do
  use Quintessence.Face, layer: :a
  import Bitwise
  # Control: Kernighan's popcount terminates for n >= 0 (the @pre); band(n, n - 1)
  # clears the lowest set bit, so the measure n decreases.
  @pre spec(n >= 0)
  @measure spec(n)
  def pc(0), do: 0
  def pc(n), do: 1 + pc(band(n, n - 1))
end
