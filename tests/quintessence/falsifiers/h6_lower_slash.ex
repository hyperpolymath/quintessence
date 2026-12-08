# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# read x / y as y.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the operator `/`

defmodule Falsify.SlashVar do
  use Quintessence.Face, layer: :a
  # `x / y` is division: f(6, 3) is 2.0, not 3.
  @post spec(result == y)
  def f(x, y) do
    x / y
  end
end
