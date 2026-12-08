# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# encoded the atom :ok as the integer 698159.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the atom `:ok`

defmodule Falsify.AtomInt do
  use Quintessence.Face, layer: :a
  # x is the integer 698159, never the atom :ok, so g(x) = 0 and this @post is FALSE.
  @pre spec(x == 698159)
  @post spec(result == 1)
  def g(x) do
    if x == :ok do
      1
    else
      0
    end
  end
end
