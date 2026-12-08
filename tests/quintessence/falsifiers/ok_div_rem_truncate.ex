# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Control for hole H6 (docs/plan/ULTRAPLAN.adoc): a correct function that must
# still verify. At b676f61 it gave four false Q-501: div and rem were encoded
# as the SMT-LIB div and mod, which do not truncate.
#
# expect-exit: 0
# expect: Control.DivRem_d_vc_post_0  z3=unsat  cvc5=unsat
# expect: Control.DivRem_r_vc_post_0  z3=unsat  cvc5=unsat
# expect: Control.DivRem_dn_vc_post_0  z3=unsat  cvc5=unsat
# expect: Control.DivRem_rn_vc_post_0  z3=unsat  cvc5=unsat
# expect: Exit=0

defmodule Control.DivRem do
  use Quintessence.Face, layer: :a
  # Control: div and rem truncate toward zero on the BEAM, and rem takes the
  # sign of the dividend: div(-7, 2) is -3, rem(-7, 2) is -1, div(-7, -2) is 3
  # and rem(-7, -2) is -1. The SMT-LIB div and mod give -4, 1, 4 and 1.
  @pre spec(x == -7)
  @post spec(result == -3)
  def d(x), do: div(x, 2)

  @pre spec(x == -7)
  @post spec(result == -1)
  def r(x), do: rem(x, 2)

  @pre spec(x == -7 and y == -2)
  @post spec(result == 3)
  def dn(x, y), do: div(x, y)

  @pre spec(x == -7 and y == -2)
  @post spec(result == -1)
  def rn(x, y), do: rem(x, y)
end
