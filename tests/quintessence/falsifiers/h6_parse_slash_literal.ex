# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61 this file failed
# with Q-501, but the parser had read x/2 as a function name and arity, encoded
# as an integer constant. It is now refused.
#
# expect-exit: 1
# expect: [Q-207]
# expect: `x/2`, read as a function name and arity

defmodule Falsify.Slash do
  use Quintessence.Face, layer: :a
  @pre spec(x == 7)
  @post spec(result == 3)
  def h(x), do: x / 2
end
