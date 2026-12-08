# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The measure
# at the recursive call substituted only the first argument.
#
# expect-exit: 1
# expect: [Q-203]
# expect: Termination measure failed for `Falsify.MeasureArgs.g/2`

defmodule Falsify.MeasureArgs do
  use Quintessence.Face, layer: :a
  # The measure n + m grows by 4 at each call; g(1, 0) calls g(0, 5), whose measure is 5 > 1.
  @pre spec(n >= 0 and m >= 0)
  @measure spec(n + m)
  def g(n, m) do
    if n == 0 do
      0
    else
      g(n - 1, m + 5)
    end
  end
end
