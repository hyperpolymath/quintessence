# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Control for hole H6 (docs/plan/ULTRAPLAN.adoc): an attribute read where it
# is used. At b676f61 the @post of f was refuted (Q-501), a false refutation:
# both uses of @k read 6.
#
# expect-exit: 0
# expect: Exit=0
# expect: Control.AttributeInOrder_f_vc_post_0  z3=unsat  cvc5=unsat
# expect: Control.AttributeInOrder_g_vc_post_0  z3=unsat  cvc5=unsat

defmodule Control.AttributeInOrder do
  use Quintessence.Face, layer: :a
  @k 5
  @post spec(result == 5)
  def f(x), do: x * 0 + @k
  @k 6
  @post spec(result == 6)
  def g(x), do: x * 0 + @k
end
