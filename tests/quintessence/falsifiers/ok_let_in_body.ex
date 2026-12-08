# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Control for hole H6 (docs/plan/ULTRAPLAN.adoc): a correct function that must
# still verify.
#
# expect-exit: 0
# expect: Control.LetBody_g_vc_post_0  z3=unsat  cvc5=unsat
# expect: Exit=0

defmodule Control.LetBody do
  use Quintessence.Face, layer: :a
  # Control: a let in the body, read correctly. g(n) = n + 2 for every n.
  @post spec(result == n + 2)
  def g(n) do
    m = n + 1
    m + 1
  end
end
