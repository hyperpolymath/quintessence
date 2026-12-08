# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier for the call rule (WP-28, step 2 of hole H6). At b676f61 this file
# failed with a solver error (an undeclared function), not with a proof. Step 1
# refuses the call; step 2 is to check it.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the call `pos/1`

defmodule Falsify.Pre do
  use Quintessence.Face, layer: :a
  @pre spec(x > 0)
  @post spec(result > 0)
  def pos(x), do: x

  # y is unconstrained, so pos's precondition is not established here.
  @post spec(result > 0)
  def caller(y), do: pos(y)
end
