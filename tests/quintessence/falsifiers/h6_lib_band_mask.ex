# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# encoded every band/2 as band(n, n - 1).
#
# expect-exit: 1
# expect: [Q-207]
# expect: `Falsify.BandMask.low3/1` is refused, not approximated
# expect: the call `band/2`

defmodule Falsify.BandMask do
  use Quintessence.Face, layer: :a
  import Bitwise
  # band(3, 7) = 3, so this @post is FALSE at n = 3.
  @pre spec(n > 0)
  @post spec(result < n)
  def low3(n), do: band(n, 7)
end
