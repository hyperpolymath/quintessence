# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Control for hole H6 (docs/plan/ULTRAPLAN.adoc): a correct function that must
# still verify.
#
# expect-exit: 0
# expect: Control.MeasureSum_g_vc_callpre_0  z3=unsat  cvc5=unsat
# expect: Control.MeasureSum_g_vc_term_0  z3=unsat  cvc5=unsat
# expect: Exit=0

defmodule Control.MeasureSum do
  use Quintessence.Face, layer: :a
  # Control: the measure n + m falls by 1 at each call and the @pre bounds it.
  @pre spec(n >= 0 and m >= 0)
  @measure spec(n + m)
  def g(n, m) do
    if n == 0 do
      0
    else
      g(n - 1, m)
    end
  end
end
