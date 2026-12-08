# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The
# recursive call read the parameter n, not the rebound n.
#
# expect-exit: 1
# expect: [Q-203]
# expect: Termination measure failed for `Falsify.LetShadow.f/1`

defmodule Falsify.LetShadow do
  use Quintessence.Face, layer: :a
  # f(1) rebinds n to 2, calls f(1) again, and never stops.
  @pre spec(n >= 0)
  @measure spec(n)
  def f(n) do
    n = n + 1
    if n > 1 do
      f(n - 1)
    else
      0
    end
  end
end
