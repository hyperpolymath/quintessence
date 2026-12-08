# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# asserted n >= 0 without a @pre.
#
# expect-exit: 1
# expect: [Q-501]
# expect: Contract `@post` refuted on `Falsify.NoPre.clear_low/1`

defmodule Falsify.NoPre do
  use Quintessence.Face, layer: :a
  import Bitwise
  # band(-4, -5) = -8, so this @post is FALSE at n = -4. There is no @pre.
  @post spec(n == 0 or result >= 0)
  def clear_low(n), do: band(n, n - 1)
end
