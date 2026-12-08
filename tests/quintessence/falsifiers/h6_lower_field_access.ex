# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61 this file failed
# with Q-501, but only from a solver error: the engine read x.f as a free name
# x_f, the same before and after x is rebound. The field access is now refused.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the field access `.f`

defmodule Falsify.Field do
  use Quintessence.Face, layer: :a
  # g(%{f: 1}, %{f: 2}) = -1, so this @post is FALSE.
  @post spec(result == 0)
  def g(p, q) do
    x = p
    v1 = x.f
    x = q
    v2 = x.f
    v1 - v2
  end
end
