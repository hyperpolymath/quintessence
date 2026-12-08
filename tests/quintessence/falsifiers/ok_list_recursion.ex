# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Control for hole H6 (docs/plan/ULTRAPLAN.adoc): a correct function that must
# still verify.
#
# expect-exit: 0
# expect: Control.ListLen_len_vc_term_0  z3=unsat  cvc5=unsat
# expect: Exit=0

defmodule Control.ListLen do
  use Quintessence.Face, layer: :a
  # Control: recursion on the tail of a list terminates; the measure is the length.
  @measure spec(length(xs))
  def len(xs) do
    case xs do
      [] -> 0
      [_ | rest] -> 1 + len(rest)
    end
  end
end
