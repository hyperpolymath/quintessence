# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The parser
# read a line that starts with - as a continuation of the line before.
#
# expect-exit: 1
# expect: [Q-207]
# expect: a line that starts with `-`

defmodule Falsify.LeadMinus do
  use Quintessence.Face, layer: :a
  # Elixir reads two expressions, `x` and `- 1`: f(5) is -1, not 4.
  @post spec(result == x - 1)
  def f(x) do
    x
    - 1
  end
end
