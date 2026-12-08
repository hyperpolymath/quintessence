# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# assumed the @pre on entry and never checked it at the recursive call, so the
# measure's lower bound held only for the first call.
#
# expect-exit: 1
# expect: [Q-501]
# expect: Contract `@pre` refuted at a recursive call in `Falsify.PreAtCall.f/2`

defmodule Falsify.PreAtCall do
  use Quintessence.Face, layer: :a
  # f(5, 1) calls f(4, 2), ..., f(-1, 7), ... and never stops: m only grows.
  @pre spec(n >= 0)
  @measure spec(n)
  def f(n, m) do
    if m == 0 do
      0
    else
      f(n - 1, m + 1)
    end
  end
end
