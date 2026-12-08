# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Control for hole H6 (docs/plan/ULTRAPLAN.adoc): a correct function that must
# still verify.
#
# expect-exit: 0
# expect: Control.TiniTwo_f_vc_tini  z3=unsat  cvc5=unsat
# expect: Exit=0

defmodule Control.TiniTwo do
  use Quintessence.Face, layer: :a
  # Control: two confidential inputs; the result depends only on the public one.
  @secret [a: :confidential, b: :confidential, p: :public]
  def f(a, b, p), do: p + 1
end
