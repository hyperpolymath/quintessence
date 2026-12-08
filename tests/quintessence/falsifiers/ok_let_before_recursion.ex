# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Control for hole H6 (docs/plan/ULTRAPLAN.adoc): a correct function that must
# still verify. At b676f61 it gave a false Q-203: the recursive call lost the
# let.
#
# expect-exit: 0
# expect: Control.LetRec_f_vc_callpre_0  z3=unsat  cvc5=unsat
# expect: Control.LetRec_f_vc_term_0  z3=unsat  cvc5=unsat
# expect: Exit=0

defmodule Control.LetRec do
  use Quintessence.Face, layer: :a
  # Control: a let before the recursive call. The call is on m = n - 1, which
  # the @pre bounds below and the measure n decreases to.
  @pre spec(n >= 0)
  @measure spec(n)
  def f(n) do
    m = n - 1
    if n > 0 do
      f(m)
    else
      0
    end
  end
end
