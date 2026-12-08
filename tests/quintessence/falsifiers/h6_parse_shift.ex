# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The lexer
# split `<<<` into `<<` and `<`, and the parser read x <<< 1 as x.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the operator `<<<`

defmodule Falsify.Shift do
  use Quintessence.Face, layer: :a
  import Bitwise
  # Bitwise.<<</2 shifts left: f(5) is 10, not 5.
  @post spec(result == x)
  def f(x), do: x <<< 1
end
