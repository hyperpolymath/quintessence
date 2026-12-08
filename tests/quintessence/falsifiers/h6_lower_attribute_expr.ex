# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# read a module attribute that is not an integer literal as 0.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the module attribute `@offset`

defmodule Falsify.Attr do
  use Quintessence.Face, layer: :a
  @offset 5 + 5
  @post spec(result == x)
  def g(x), do: x + @offset
end
