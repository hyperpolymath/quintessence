# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The parser
# read abs x as x.
#
# expect-exit: 1
# expect: [Q-207]
# expect: a second expression on the same line

defmodule Falsify.Parenless do
  use Quintessence.Face, layer: :a
  # `abs x` is the call abs(x): f(-1) is 1, not -1.
  @post spec(result == x)
  def f(x) do
    abs x
  end
end
