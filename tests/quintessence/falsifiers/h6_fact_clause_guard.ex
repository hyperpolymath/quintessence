# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# added an n > 0 guard that Elixir does not have: pc(-1) never returns.
#
# expect-exit: 1
# expect: [Q-203]
# expect: Termination measure failed for `Falsify.PopNeg.pc/1`

defmodule Falsify.PopNeg do
  use Quintessence.Face, layer: :a
  import Bitwise
  @measure spec(n)
  def pc(0), do: 0
  def pc(n), do: 1 + pc(band(n, n - 1))
end
