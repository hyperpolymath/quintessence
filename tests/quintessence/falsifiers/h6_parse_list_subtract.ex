# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The parser
# read -- as two minus signs.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the operator `--`

defmodule Falsify.ListSub do
  use Quintessence.Face, layer: :a
  # `--` is list subtraction: f([1], []) is [1] == [], which is false.
  @post spec(result == true)
  def f(l, m) do
    (l -- m) == (m -- l)
  end
end
