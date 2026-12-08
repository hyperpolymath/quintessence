# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The parser
# stopped the body at `rescue` and dropped the `rescue` and `else` clauses.
#
# expect-exit: 1
# expect: [Q-207]
# expect: `rescue` where `end` should be

defmodule Falsify.Rescue do
  use Quintessence.Face, layer: :a
  # When the body does not raise, `else` maps its value: f(5) is 6, not 5.
  @post spec(result == x)
  def f(x) do
    x
  rescue
    _ -> 0
  else
    y -> y + 1
  end
end
