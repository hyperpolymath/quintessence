# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# encoded only the first arm of the case expression.
#
# expect-exit: 1
# expect: [Q-207]
# expect: this `case` expression

defmodule Falsify.CaseArm do
  use Quintessence.Face, layer: :a
  @post spec(result == 1)
  def k(x) do
    case x do
      0 -> 1
      _ -> 2
    end
  end
end
